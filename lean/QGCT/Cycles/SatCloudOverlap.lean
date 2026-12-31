module

public import QGCT.Cycles.SatCloudAssignments

/-!
# One prefix passes the probe and half the assignment tests

No distribution on inputs is assumed. A short counting argument
extracts a single trial surviving many assignment probes from
pointwise guarantees on an arbitrary finite list.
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

theorem half_row {Z : Type} [Fintype Z] (A : Finset (Fin q)) (R : Fin q → Z → Prop)
    [∀ j z, Decidable (R j z)] (hq : 0 < q) (ha : 2*q ≤ 3*A.card)
    (hr : ∀ z, 2*q ≤ 3*(univ.filter fun j => R j z).card) :
    ∃ j ∈ A, Fintype.card Z ≤ 2*(univ.filter (R j)).card := by
  have hc (z : Z) : A.card ≤ 2*(A.filter fun j => R j z).card := by
    have ht : (A.filter fun j => ¬ R j z).card ≤
        (univ.filter fun j => ¬ R j z).card :=
      card_le_card (filter_subset_filter _ (subset_univ A))
    have hh := card_filter_add_card_filter_not (s := A) (fun j => R j z)
    have he := card_filter_add_card_filter_not (s := univ) (fun j => R j z)
    rw [card_univ,Fintype.card_fin] at he
    have := hr z
    omega
  have he : (∑ j ∈ A, (univ.filter (R j)).card) =
      ∑ z, (A.filter fun j => R j z).card := by
    simpa only [sum_boole,Nat.cast_id] using (sum_comm (s := A) (t := univ)
      (f := fun (j : Fin q) (z : Z) => if R j z then (1 : ℕ) else 0))
  by_contra! hh
  have hp : A.Nonempty := card_pos.mp (by omega)
  have hl := sum_lt_sum_of_nonempty hp hh
  rw [← mul_sum,he] at hl
  have ht := sum_le_sum (s := univ) (fun z _ => hc z)
  rw [← mul_sum] at ht
  simp only [sum_const,smul_eq_mul,card_univ,mul_comm] at hl ht
  omega

theorem count_yes {c : Bool} {P : Fin q → ℕ → Word} (h : AccurateList f n m t c P)
    (ht : 3 ≤ t) (hc : c = false) {x : Word} (hm : x.length = m) (hp : x ∈ sat.language) :
    2*q ≤ 3*(univ.filter fun j => f (P j m ++ x) = true).card := by
  have hb := (Nat.mul_le_mul_right _ ht).trans (h.bound x hm.le hp)
  have he := card_filter_add_card_filter_not (s := univ) (fun j => f (P j m ++ x) = true)
  rw [card_univ,Fintype.card_fin] at he
  rw [failures,hc,hm] at hb
  simp only [Bool.not_eq_true] at he
  omega

theorem AccurateList.common {c : Bool} {P : Fin q → ℕ → Word} (h : AccurateList f n m t c P)
    (ht : 3 ≤ t) (hc : c = false) {a : ℕ} (hm : nameBudget a ≤ m) :
    ∃ j, f (P j m ++ probe m) = true ∧ 2^(2^a) ≤ 2*(passes f (P j m) m a).card := by
  have hu : 23 ≤ m := by unfold nameBudget at hm;omega
  obtain ⟨j,hj,he⟩ := half_row _ (fun j z => f (P j m ++ test m z) = true) h.nonempty
    (count_yes h ht hc (probe_length hu) (probe_good m))
    (fun z => count_yes h ht hc (test_length hm z) (test_positive m z))
  exact ⟨j,(mem_filter.mp hj).2,by simpa [BitString,passes] using he⟩

theorem noisy_lower {M : ℕ → ℕ} (h : Approx (thin M) n m t)
    (ht : 3 ≤ t) {a : ℕ} (hm : nameBudget a ≤ m) :
    ((M n).size-1) * scale a ≤ n-m+11 := by
  obtain ⟨q,c,P,hP⟩ := h
  have hu : 23 ≤ m := by unfold nameBudget at hm;omega
  have hn : 1 ≤ n := by
    have := hP.lengths ⟨0,hP.nonempty⟩ m le_rfl
    omega
  have hc : c = false := (hP.unified (blank n) (blank_length n) (blank_no hn)).symm.trans
    (thin_no M (blank_no hn))
  obtain ⟨j,hj,hq⟩ := hP.common ht hc hm
  have hl := hP.lengths j m le_rfl
  have hp := few_passes hu hl hj a
  have hb : M n < 2^(((P j m).length+11)/scale a+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2^(2^a))
    rw [pow_succ]
    nlinarith only [hp,Nat.mul_le_mul_left (M n) hq]
  have hs := Nat.size_le.mpr hb
  rw [show n-m = (P j m).length by omega]
  apply (Nat.le_div_iff_mul_le (by unfold scale;positivity : 0 < scale a)).mp
  exact Nat.sub_le_iff_le_add.mpr hs

end Suffix

end CloudGeometry

end QGCT.Cycles
