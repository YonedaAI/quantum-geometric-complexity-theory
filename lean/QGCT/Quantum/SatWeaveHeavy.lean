module

public import QGCT.Quantum.SatWeaveRare

/-!
# Grouping tables by their expensive shared gates
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

variable {Ω : Type} {μ : Gauge Ω} {s : ℕ} {f : Signal Ω}

open QGCT.Quantum.Unbranched

namespace Test

variable {C : Circuit signature L 1} (T : Test L)
    {γ q : ℕ} {H : Finset (BooleanFunction T.b)}

def scale (γ : ℕ) := 8192*γ

def high (C : Circuit signature L 1) (γ : ℕ) (h : BooleanFunction T.b) :=
  univ.filter fun g => 0 < extra C g ∧ cap T.b ≤ scale γ * complexity C T.e h g

def massAt (C : Circuit signature L 1) (P : Finset (Fin C.size)) :=
  ∑ g ∈ P, extra C g

lemma high_count (C : Circuit signature L 1) (γ : ℕ) (h : BooleanFunction T.b) :
    (T.high C γ h).card ≤ massAt C (T.high C γ h) := by
  let D := T.high C γ h
  have he : (∑ _ ∈ D, (1:ℕ)) ≤ ∑ g ∈ D, extra C g :=
    sum_le_sum fun g hg => (mem_filter.mp hg).2.1
  simpa only [massAt,D,sum_const,smul_eq_mul,Nat.mul_one] using he

/-- Even if the set of expensive gates varies with the table, each
class with the same set obeys a uniform upper estimate. -/
lemma same_charge (P : Finset (Fin C.size)) (hP : ∀ t ∈ H, T.high C γ t ⊆ P) :
    scale γ * reuse C (tariff C T.e H (cap T.b)) ≤
      scale γ * cap T.b * massAt C P + cap T.b * (2*C.size+1) := by
  have hi (g : Fin C.size) :
      scale γ * (extra C g * tariff C T.e H (cap T.b) g) ≤
      scale γ * cap T.b * (if g ∈ P then extra C g else 0) + cap T.b * extra C g := by
    by_cases hg : g ∈ P
    · rw [ite_eq_left hg]
      exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (min_le_left _ _)))
        (le_trans (le_of_eq (by ring)) (Nat.le_add_right _ _))
    by_cases hu : 0 < extra C g
    · have he : scale γ * (H.sup fun t => complexity C T.e t g) ≤ cap T.b := by
        rcases H.eq_empty_or_nonempty with e | hH
        · simp [e]
        obtain ⟨t,ht,hh⟩ := exists_mem_eq_sup H hH (fun t => complexity C T.e t g)
        rw [hh]
        exact le_of_not_gt fun hk => hg (hP t ht (mem_filter.mpr ⟨mem_univ _,hu,hk.le⟩))
      have hv : scale γ * tariff C T.e H (cap T.b) g ≤ cap T.b :=
        (Nat.mul_le_mul_left _ (min_le_right _ _)).trans he
      rw [ite_eq_right hg,Nat.mul_zero,zero_add,Nat.mul_left_comm,Nat.mul_comm (cap T.b)]
      exact Nat.mul_le_mul_left _ hv
    simp [show extra C g = 0 by omega]
  have hu := sum_le_sum (s:=univ) fun g _ => hi g
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← sum_filter] at hu
  rw [show univ.filter (· ∈ P) = P by simp] at hu
  exact hu.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (extra_total C)))

lemma same_cap (P : Finset (Fin C.size)) (hP : ∀ t ∈ H, T.high C γ t ⊆ P)
    (hg : 2*C.size+1 ≤ γ*2^T.b) (hr : 8192 * massAt C P ≤ 2^T.b) :
    4096 * reuse C (tariff C T.e H (cap T.b)) ≤ cap T.b * 2^T.b := by
  have hγ : 0 < γ := by
    by_contra! h
    rw [show γ = 0 by omega,Nat.zero_mul] at hg
    omega
  have hu := T.same_charge P hP
  have he := hu.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left (cap T.b) hg))
  have hv := Nat.mul_le_mul_left (γ*cap T.b) hr
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*γ by omega)
  unfold scale at he
  nlinarith only [he,hv]

end Test

end QGCT.Quantum.SatWeave
