module

public import QGCT.Gap.FastLinear

/-!
# Constant distortion on functions with exponential two-row periods

Fix any positive integer r. The test may be restricted to essential
self-dual functions whose least two-row period and least optimal
budget exceed 2^floor((m+3)r/(12r+1)). Their unrestricted per-copy
costs still simulate arbitrary nonprojection functions up to a factor
depending only on r.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Fast

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Colors Lift Support FourCube

variable {r n k : ℕ} {f : BooleanFunction (n+1)} {g : BooleanFunction k}

def ExponentialPeriod (r m : ℕ) (f : BooleanFunction m) : Prop :=
  ∃ a b, Period f a b ∧ 2^((m+3)*r/(12*r+1)) < a

theorem linear_stage (t : ℕ) :
    ∃ (n : ℕ) (f : BooleanFunction (n+1)) (a b : ℕ),
      n+4 = 12*2^t ∧ 2^(2^t) ≤ a ∧ Period f a b ∧ poolCost {f} ≤ 300*2^t := by
  let s := Myc.stage t
  let := s.finite
  have h (m : ℕ) (g : BooleanFunction m) (he : m+3 = 12*2^t)
      (hg : Period g s.a s.b) (hc : poolCost {g} ≤ 25*(m+3)) :
      ∃ (n : ℕ) (f : BooleanFunction (n+1)) (a b : ℕ),
        n+4 = 12*2^t ∧ 2^(2^t) ≤ a ∧ Period f a b ∧ poolCost {f} ≤ 300*2^t := by
    cases m with
    | zero => have := Nat.two_pow_pos t; omega
    | succ m => exact ⟨m,g,s.a,s.b,he,s.large,hg,by omega⟩
  exact h _ s.M.target s.arity s.period (linear_cost (stage_linear t))

theorem long_stage (hr : 0 < r) (hk : 2 ≤ k) :
    ∃ (n : ℕ) (f : BooleanFunction (n+1)) (a b : ℕ), Period f a b ∧
      2^((width n k + 3)*r/(12*r+1)) < a ∧ poolCost {f} ≤ 3000*r*k ∧
      width n k ≤ 125*r*k := by
  let u := (2*k+6)*r
  let t := Nat.log 2 u + 1
  have hp : 0 < u := by unfold u; positivity
  have hl : (2*k+6)*r < 2^t := Nat.lt_pow_succ_log_self (by decide) _
  have hu : 2^t ≤ 10*r*k := by
    rw [show t = Nat.log 2 u+1 by rfl,pow_succ]
    have hw := Nat.pow_log_le_self 2 hp.ne'
    unfold u at hw
    linarith only [hw,Nat.mul_le_mul_right r hk]
  obtain ⟨n,f,a,b,he,ha,hf,hc⟩ := linear_stage t
  have h₁ := width_le n k
  have h₂ : (width n k+3)*r < (12*r+1)*2^t := by
    linarith only [hl,Nat.mul_le_mul_right r h₁,congrArg (· * r) he]
  refine ⟨n,f,a,b,hf,lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) ?_) ha,?_,?_⟩
  · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm (2^t)]; exact h₂)
  · linarith only [hc,hu]
  linarith only [h₁,he,hu,hk,Nat.mul_le_mul_right k hr]

theorem simulation (hr : 0 < r) (hg : g ∉ inputs k) :
    ∃ (m : ℕ) (h : BooleanFunction m), m ≤ 125*r*(k+2) ∧ ExponentialPeriod r m h ∧
      Comparison {g} {h} (6000*r+183) 36 := by
  obtain ⟨n,f,a,b,hf,ha,hc,hw⟩ := long_stage hr (arity_pos {g})
  obtain ⟨hu,⟨v⟩⟩ := realized hf.uses g
  have hh := class_comparison hf.uses hg
  refine ⟨_,realize f g,hw.trans (Nat.mul_le_mul_left _ (arity_le _)),
    ⟨a,b,hf.transfer hu v,ha⟩,⟨?_,hh.lower,hh.decode⟩⟩
  intro N
  have hs : ¬ ({g} : Pool k) ⊆ inputs k := fun h => hg (h rfl)
  have ht := trim_upper {g} N
  rw [reduced_pool] at ht
  have hn := nonfree hs N
  apply (transfer_upper f (reduced g) N).trans
  linarith only [ht,hn,batchCost_upper {f} N,arity_batch hs N,Nat.mul_le_mul_left N hc,
    Nat.mul_le_mul_left r (arity_batch hs N)]

theorem constant_period (hr : 0 < r) :
    ConstantDistortion ↔ ∃ d : ℕ, ∀ (m : ℕ) (h : BooleanFunction m),
      ExponentialPeriod r m h → HasFactor {h} d := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d,fun m f _ => h m f⟩
  rintro ⟨d,h⟩
  refine ⟨(6000*r+183)*d+36,?_⟩
  intro k g
  by_cases hg : g ∈ inputs k
  · exact free_factor (Set.singleton_subset_iff.mpr hg) _
  obtain ⟨m,w,_,hw,hc⟩ := simulation hr hg
  exact hc.factor (h m w hw)

end QGCT.Gap.Slices.Fast
