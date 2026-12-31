module

public import QGCT.Masking.QueryMagnitude
public import QGCT.Masking.NoiseOrderLower

/-!
# Arbitrary schedules of tensor orders

The schedule at each width may be infinite. Clip the largest
available even half-order at the width. This parameter completely
determines the polynomial preservation threshold, even if every
odd order is available and all even tensor entries lose their signs.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Filter Asymptotics
open Cslib.Circuits
open scoped Classical

namespace Coherent.Magnitude

variable {n k m : ℕ} {U : Set ℕ} {f g : BooleanFunction n}

def Signed (U : Set ℕ) (f g : BooleanFunction n) :=
  ∀ d ∈ U, ∀ xs : Fin d → BitString n, moment f xs = moment g xs

def Unsigned (U : Set ℕ) (f g : BooleanFunction n) := ∀ d ∈ U, Same f g d

def extent (U : Set ℕ) (n : ℕ) :=
  Nat.findGreatest (fun j => ∃ t ≥ j, 2*t ∈ U) n

theorem le_extent (h : 2*k ∈ U) : min n k ≤ extent U n :=
  Nat.le_findGreatest (min_le_left ..) ⟨k,min_le_right ..,h⟩

theorem attained (h : 0 < extent U n) : ∃ t ≥ extent U n, 2*t ∈ U := by
  unfold extent at *
  obtain ⟨k,_,hk,ht⟩ := Nat.findGreatest_pos.mp h
  exact Nat.findGreatest_spec (P := fun j => ∃ t ≥ j, 2*t ∈ U) hk ht

theorem Unsigned.at_extent (h : Unsigned U f g) : Same f g (2*extent U n) := by
  rcases Nat.eq_zero_or_pos (extent U n) with he|he
  · rw [he,mul_zero]
    intro xs
    simp [moment]
  obtain ⟨t,ht,hu⟩ := attained he
  exact (h _ hu).lower ht

theorem balanced_size (f : BooleanFunction n) : size (Noise.balance f) ≤ size f+4 := by
  have hx : size (fun x : BitString (n+1) => x 0) ≤ 0 :=
    (Synthesis.of_mem (s := inputs (n+1)) (f := fun x => x 0) ⟨0,rfl⟩).complexity_le
  have hh : size (f ∘ Noise.rest) ≤ size f := complexity_select f Fin.succ
  apply (Boolean.complexity_xor_le (fun x : BitString (n+1) => x 0) (f ∘ Noise.rest)).trans
  exact (Nat.add_le_add_right (Nat.add_le_add hx hh) 4).trans (by simp)

theorem balanced_signed (h : SampleAgreement f g (2*k)) (he : extent U (n+1) = k)
    (hk : k < n+1) : Signed U (Noise.balance f) (Noise.balance g) := by
  intro d hd xs
  rcases Nat.even_or_odd d with hv|ho
  · obtain ⟨j,rfl⟩ := even_iff_exists_two_mul.mp hv
    have hh := (le_extent (n := n+1) hd).trans_eq he
    exact Noise.balance_agree (k := k) (h.agreement _ le_rfl) _ (by omega) xs
  rw [Noise.balanced_odd _ ho,Noise.balanced_odd _ ho]

theorem balanced_class (hm : 0 < m) (hf : 2*k*m+m ≤ n) (he : extent U (n+1) = k)
    (hk : k < n+1) :
    ∃ f g : BooleanFunction (n+1), Signed U f g ∧ size g ≤ easyBudget (n+1)+4 ∧
      2^m ≤ classExponent (n+1) (batchSize f) := by
  obtain ⟨g,hg,hc⟩ := many_padded_matches hm hf
  rw [← Set.ncard_image_of_injective _ (Noise.balance_injective _)] at hc
  obtain ⟨_,⟨f,hf,rfl⟩,hu⟩ := Noise.class_lower _ hc
  have ht : easyBudget n ≤ easyBudget (n+1) := by unfold easyBudget; gcongr <;> omega
  exact ⟨_,_,balanced_signed hf he hk,(balanced_size g).trans
    (Nat.add_le_add_right (hg.trans ht) _),hu⟩

theorem witness (U : Set ℕ) (n : ℕ) :
    ∃ f g : BooleanFunction n, Signed U f g ∧ size g ≤ easyBudget n + 4 ∧
      2^((n-1)/(2*extent U n+1)) ≤ classExponent n (batchSize f) := by
  rcases Nat.eq_zero_or_pos ((n-1)/(2*extent U n+1)) with hz|hz
  · let g : BooleanFunction n := fun _ => false
    have hg : size g ≤ 1 := (Synthesis.const (s := inputs n) false).complexity_le
    exact ⟨g,g,fun _ _ _ => rfl,hg.trans (by omega),by simp [hz,classExponent]⟩
  have hn : 0 < n := by
    have ht := Nat.div_le_self (n-1) (2*extent U n+1)
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let k := extent U (d+1)
  change 0 < d/(2*k+1) at hz
  have hl := Nat.mul_div_le d (2*k+1)
  have hu := (Nat.le_mul_of_pos_right (2*k+1) hz).trans hl
  exact balanced_class hz (by simpa [add_mul] using hl)
    (show extent U (d+1) = k from rfl) (by omega)

end Coherent.Magnitude

end QGCT.Masking
