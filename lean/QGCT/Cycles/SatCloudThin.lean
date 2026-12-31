module

public import QGCT.Cycles.SatCloudCapacity

/-!
# A sharp barrier from the density of satisfying witnesses

The bit marks just those positive words with sufficiently small
witness support. Its clouds are bounded by a prescribed function.
On a literal suffix restriction the synchronized probe forces a large
accepting subcube, ruling out any deeper copy of the full table.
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

def Cap (f : Word → Bool) (n M : ℕ) := ∀ t, Cloud f n t → t ≤ M

def thin (M : ℕ → ℕ) (x : Word) :=
  decide (x ∈ sat.language ∧ M x.length * Fintype.card (Accepted x x.length) < 2^x.length)

theorem thin_iff (M : ℕ → ℕ) {x : Word} (hx : x.length = n) :
    thin M x = true ↔ x ∈ sat.language ∧ M n * Fintype.card (Accepted x n) < 2^n := by
  rw [thin,decide_eq_true_iff,hx]

theorem thin_no (M : ℕ → ℕ) {x : Word} (hx : x ∉ sat.language) :
    thin M x = false := Bool.eq_false_iff.mpr fun h => hx (((thin_iff M rfl).mp h).1)

theorem thin_cap (M : ℕ → ℕ) (n : ℕ) : Cap (thin M) n (M n) := by
  intro t C
  have hs : Separated C.sample n := ⟨C.sample_length,C.light,C.orthogonal⟩
  have hh (i : Fin t) : 2^n ≤ M n * Fintype.card (Accepted (C.sample i) n) := by
    by_contra! h
    have he := (thin_iff M (C.sample_length i)).mpr ⟨C.light i,h⟩
    rw [C.same,thin_no M C.dark] at he
    contradiction
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^n)
  calc
    _ = ∑ _i : Fin t, (2:ℕ)^n := by simp
    _ ≤ ∑ i, M n * Fintype.card (Accepted (C.sample i) n) := sum_le_sum (fun i _ => hh i)
    _ ≤ _ := by rw [← mul_sum];exact Nat.mul_le_mul_left _ hs.witness_card

theorem thin_restriction {M : ℕ → ℕ} (h : Contains (thin M) n m) (hm : 23 ≤ m) :
    ∃ P : Word, P.length + m = n ∧ Preserve P m ∧ M n < 2^clauses P m := by
  obtain ⟨c,hc,P,hP,he⟩ := h
  have hl := hP m le_rfl
  have hn : 1 ≤ n := by omega
  have hf : c = false := (hc (blank n) (blank_length n) (blank_no hn)).symm.trans
    (thin_no M (blank_no hn))
  have ht (x : Word) (hx : x.length = m) (hp : x ∈ sat.language) :
      P m ++ x ∈ sat.language ∧ M n * Fintype.card (Accepted (P m ++ x) n) < 2^n := by
    have hw := (he x hx.le).mp hp
    rw [hf,hx] at hw
    exact (thin_iff M (by rw [List.length_append,hx,hl] : (P m ++ x).length = n)).mp
      (Bool.eq_true_of_not_eq_false hw)
  have hp : Preserve (P m) m := fun x hx hx' => (ht x hx hx').1
  refine ⟨P m,hl,hp,?_⟩
  have hx : (P m ++ probe m).length = n := by rw [List.length_append,probe_length hm,hl]
  obtain ⟨hs,hq⟩ := ht _ (probe_length hm) (probe_good m)
  obtain ⟨w,hw⟩ := (row_iff hx).mp hs
  have hb := (hp.certificate hx w hw).budget
  by_contra! h
  exact hq.not_ge (hb.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ h))

theorem thin_lower_length {M : ℕ → ℕ} (h : Contains (thin M) n m)
    {c : ℕ} (hm : large c ≤ m) (hr : 1 ≤ r) (hs : 2^r ≤ M n + 1) :
    c*(r*m) ≤ (c+1)*(n-m) := by
  obtain ⟨P,hP,_,ht⟩ := thin_restriction h (by unfold large at hm;omega)
  have hk := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hs.trans ht)
  have ha : 2*(c+1+1)*overhead (3*(c+1)) ≤ m := by
    change 2*(c+2)*overhead (3*(c+1)) ≤ m
    unfold large at hm
    omega
  apply compare hm hr
  rw [show n-m = P.length by omega]
  exact (Nat.mul_le_mul_right _ hk).trans (core_relative _ ha)

end Suffix

end CloudGeometry

end QGCT.Cycles
