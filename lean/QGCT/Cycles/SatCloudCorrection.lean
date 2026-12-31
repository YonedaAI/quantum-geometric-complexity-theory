module

public import QGCT.Cycles.SatCloudDenseEnd

/-!
# A one-point correction on each terminal subcube

Erase a dense positive label exactly when a prefix has odd SAT
parity. The resulting unrestricted label agrees on all negative
words. Separated positives in the erased class have bounded size.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Census

variable {M L a : ℕ}

theorem cap_of_density (hf : ∀ x : Word, x.length = n → x ∉ sat.language → f x = false)
    (hs : ∀ x : Word, x.length = n → x ∈ sat.language → f x = false →
      2^n ≤ Fintype.card (Accepted x n) * M) : Cap f n M := by
  intro t C
  have hsep : Separated C.sample n := ⟨C.sample_length,C.light,C.orthogonal⟩
  have hh (i : Fin t) : 2^n ≤ Fintype.card (Accepted (C.sample i) n) * M :=
    hs _ (C.sample_length i) (C.light i) ((C.same i).trans (hf _ C.base_length C.dark))
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^n)
  calc
    _ = ∑ _i : Fin t, (2:ℕ)^n := by simp
    _ ≤ ∑ i, Fintype.card (Accepted (C.sample i) n) * M := sum_le_sum (fun i _ => hh i)
    _ ≤ _ := by rw [← sum_mul,mul_comm M];exact Nat.mul_le_mul_right _ hsep.witness_card

def parity (m : ℕ) (P : Word) := total m (fun x => decide (P ++ x ∈ sat.language))

theorem select_exists (hm : 46 ≤ m) (a : ℕ) (P : Word) :
    ∃ y : Word, y.length = m ∧ (parity m P = true →
      P ++ y ∈ sat.language ∧ 2^(P.length+m) ≤
       Fintype.card (Accepted (P ++ y) (P.length+m)) * 2^(limit P.length a)) := by
  by_cases h : parity m P = true
  · have hp : ∃ x : Word, P ++ x ∈ sat.language := by
      by_contra! hu
      have hz : parity m P = 0 := sum_eq_zero fun u _ => decide_eq_false (hu _)
      exact Bool.false_ne_true (hz.symm.trans h)
    obtain ⟨x,hx⟩ := hp
    obtain ⟨y,hy,ht⟩ := dense_end hx hm a
    exact ⟨y,hy,fun _ => ht⟩
  exact ⟨List.replicate m false,by simp,fun he => (h he).elim⟩

def select (hm : 46 ≤ m) (a : ℕ) (P : Word) := Classical.choose (select_exists hm a P)

theorem total_point {w : Word} (hw : w.length = m) (b : Bool) :
    total m (fun x => if x = w then b else 0) = b := by
  subst m
  rw [total,sum_eq_single w.get]
  · simp
  · intro u _ h
    exact ite_eq_right (fun he => h (List.ofFn_injective (he.trans (List.ofFn_get w).symm)))
  simp

def corrected (hm : 46 ≤ m) (L a : ℕ) (x : Word) :=
  decide (x ∈ sat.language) + if x.drop L = select hm a (x.take L) then
    parity m (x.take L) else 0

theorem corrected_append (hm : 46 ≤ m) (a : ℕ) (P y : Word) :
    corrected hm P.length a (P ++ y) = decide (P ++ y ∈ sat.language) +
      if y = select hm a P then parity m P else 0 := by
  rw [corrected,List.drop_left,List.take_left]

theorem corrected_even (hm : 46 ≤ m) (L a : ℕ) :
    ¬ OddEnd (corrected hm L a) (L+m) m := by
  rintro ⟨P,hP,he⟩
  have hL : L = P.length := by omega
  subst L
  simp only [corrected_append,total_add,total_point
    (w := select hm a P) (Classical.choose_spec (select_exists hm a P)).1,
    parity,BooleanRing.add_self] at he
  exact Bool.false_ne_true he

theorem erased_dense (hm : 46 ≤ m) (a L : ℕ) (x : Word) (hx : x.length = L+m)
    (he : corrected hm L a x ≠ decide (x ∈ sat.language)) :
    x ∈ sat.language ∧ 2^(L+m) ≤ Fintype.card (Accepted x (L+m)) * 2^(limit L a) := by
  have hl : (x.take L).length = L := by rw [List.length_take,hx];omega
  have hh : x.drop L = select hm a (x.take L) := by
    by_contra hu
    exact he (by rw [corrected,ite_eq_right hu,add_zero])
  have hp : parity m (x.take L) = true := by
    by_contra hu
    exact he (by rw [corrected,ite_eq_left hh,Bool.eq_false_iff.mpr hu];exact add_zero _)
  have hu := (Classical.choose_spec (select_exists hm a (x.take L))).2 hp
  change x.take L ++ select hm a (x.take L) ∈ sat.language ∧
      2^((x.take L).length+m) ≤ Fintype.card (Accepted
       (x.take L ++ select hm a (x.take L)) ((x.take L).length+m)) *
        2^(limit (x.take L).length a) at hu
  rwa [← hh,List.take_append_drop,hl] at hu

theorem corrected_cap (hm : 46 ≤ m) (a L : ℕ) (hM : 2^(limit L a) ≤ M) :
    Cap (corrected hm L a) (L+m) M := by
  apply cap_of_density
  · intro x hx hno
    by_contra he
    exact hno (erased_dense hm a L x hx (by rwa [decide_eq_false hno])).1
  intro x hx hy he
  exact (erased_dense hm a L x hx (by rw [he,decide_eq_true hy];decide)).2.trans
    (Nat.mul_le_mul_left _ hM)


end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
