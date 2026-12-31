module

public import QGCT.Quantum.SatNeighborGap
public import QGCT.Quantum.SatFlowFamily
public import QGCT.Quantum.SatFlowCondition

/-!
# Public controls and surviving Hamming edges
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatNeighbor

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum
open scoped Classical BigOperators

variable {b c d a z p m n L k : ℕ}

variable {I K : Type} {f : BitString n → K} {θ : BitString n → I}
    {X A Z : Type*} [Fintype X] [Fintype A] [Fintype Z]
    {e : BitString n → BitString L} {T : ℕ} {δ : ℝ}
/-- Edges across which the decision must change while all the public
controls in θ stay fixed. -/
def mask (f : BitString n → K) (θ : BitString n → I) (x y : BitString n) : ℝ :=
  if hammingDist x y = 1 ∧ f x ≠ f y ∧ θ x = θ y then 1 else 0

lemma mask_nonneg (f : BitString n → K) (θ : BitString n → I) (x y : BitString n) :
    0 ≤ mask f θ x y := by unfold mask; split <;> norm_num

@[simp] lemma mask_ne {x y : BitString n} :
    mask f θ x y ≠ 0 ↔ hammingDist x y = 1 ∧ f x ≠ f y ∧ θ x = θ y := by simp [mask]

lemma mask_symm (f : BitString n → K) (θ : BitString n → I) (x y : BitString n) :
    mask f θ x y = mask f θ y x := by
  simp only [mask,hammingDist_comm x y,ne_comm (a:=f x),eq_comm (a:=θ x)]

lemma count_boundary (f : BitString n → K) :
    ((boundary f univ).card : ℝ) =
      ∑ x, ∑ y, if hammingDist x y = 1 ∧ f x ≠ f y then (1:ℝ) else 0 := by
  let p (z : BitString n × BitString n) := hammingDist z.1 z.2 = 1 ∧ f z.1 ≠ f z.2
  have h : boundary f univ = univ.filter p := by ext z; simp [p]
  rw [h,← sum_boole,Fintype.sum_prod_type]

lemma mask_mass (f : BitString n → K) (θ : BitString n → I) :
    (drift f - drift θ) * 2^n ≤ mass (mask f θ) := by
  rw [drift,drift,← sub_div,div_mul_cancel₀ _ (by positivity),count_boundary,
    count_boundary,← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases h : f x = f y <;> by_cases k : θ x = θ y <;>
    by_cases d : hammingDist x y = 1 <;> norm_num [mask,h,k,d]

@[simp] lemma drift_const (c : K) : drift (fun _ : BitString n => c) = 0 := by
  simp [drift,count_boundary]

private lemma hamming_unique {x y v : BitString n} {i : Fin n}
    (hy : hammingDist x y = 1) (hv : hammingDist x v = 1)
    (hi : x i ≠ y i) (hj : x i ≠ v i) : y = v := by
  have h (u : BitString n) (hu : hammingDist x u = 1) (hi : x i ≠ u i)
      (j : Fin n) (hne : j ≠ i) : x j = u j := by
    by_contra hz
    exact hne (card_le_one.mp (le_of_eq hu) j
      (mem_filter.mpr ⟨mem_univ _,hz⟩) i (mem_filter.mpr ⟨mem_univ _,hi⟩))
  funext j
  by_cases hz : j = i
  · subst j
    cases h₀ : x i <;> cases h₁ : y i <;> cases h₂ : v i <;> simp_all
  exact (h y hy hi j hz).symm.trans (h v hv hj j hz)

lemma projection_budget (hp : Projection e) (f : BitString n → K)
    (θ : BitString n → I) (x : BitString n) (a : Fin L) :
    addressIncidence (mask f θ x) (e x) e a ≤ 1 := by
  unfold addressIncidence mask
  simp_rw [← ite_and, sum_boole]
  norm_cast
  refine card_le_one.mpr ?_
  intro y hy z hz
  obtain ⟨hxy,hd,_⟩ := (mem_filter.mp hy).2
  obtain ⟨hxz,he,_⟩ := (mem_filter.mp hz).2
  rcases hp a with ⟨c,hc⟩|⟨i,hi⟩
  · exact (hxy ((hc x).trans (hc y).symm)).elim
  rw [hi,hi] at hxy hxz
  exact hamming_unique hd he hxy hxz

end QGCT.Quantum.SatNeighbor
