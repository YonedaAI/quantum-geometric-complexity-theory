module

public import QGCT.Contextual.Loss
public import QGCT.Contextual.Parity

/-!
# Twenty-four wire loss, with explicit synthesis costs

If all functions of a bundle cost at most r individually, a naive
submodular bound for 24 wires is 24r. A half-defect realization forces
the stricter 23.5r plus a fixed number of gate charges.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Finset

namespace QGCT.Contextual

variable {n d b : ℕ} {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {p : SubmodPrice n b}

/-- A sufficient budget for one test. -/
def overhead (d : ℕ) := 1 + 2^d*(4*d+1)

theorem line_cost (T : Pool n) (z : BitString n → BitString d) {r : ℕ}
    (h : ∀ f ∈ post z, p.singleGain T f ≤ r) {a : BitString d} (ha : a ≠ blank d) :
    p.gain T (line z a) ≤ (d-1)*r + overhead d * b := by
  obtain ⟨j, hj⟩ := direction ha
  let y := collapse a j ∘ z
  let s := univ.erase j
  let V : Pool n := wire y '' (↑s : Set (Fin d))
  let Z : Pool n := {fun _ => false}
  have hV : p.gain T V ≤ (d-1)*r := by
    have hs : s.card = d-1 := by simp [s]
    rw [← hs]
    exact p.gain_wires T (wire y) s (fun i _ => h _ ⟨fun u => collapse a j u i,rfl⟩)
  have hZ : p.gain T Z ≤ b := p.gain_const T false
  have hw (i) : wire y i ∈ T ∪ (V ∪ Z) := by
    right
    by_cases he : i = j
    · subst i
      right
      exact Set.mem_singleton_iff.mpr (funext fun x => collapse_fixed hj (z x))
    left
    exact ⟨i, mem_erase.mpr ⟨he,mem_univ _⟩,rfl⟩
  have h₁ := (p.gain_union T V Z).trans (Nat.add_le_add hV hZ)
  have h₂ := collect_bound p _ y hw
  have hu := (p.gain_mono T (Set.subset_union_right (s := V ∪ Z) (t := parities y))).trans
    (p.gain_chain T (V ∪ Z) (parities y)).le
  refine (p.gain_mono T (line_collapse z a j)).trans (hu.trans ?_)
  refine (Nat.add_le_add h₁ h₂).trans ?_
  unfold overhead
  exact le_of_eq (by ring)

theorem outside_cost (T : Pool n) (z : BitString n → BitString d) {a c : BitString d}
    (h : sign a c = -1) :
    p.gain T (parities z) ≤ p.gain T (point z a ∪ line z c) + overhead d * b := by
  let U := point z a ∪ line z c
  have ha : parity a ∘ z ∈ T ∪ U := Or.inr (Or.inl rfl)
  have hc : line z c ⊆ T ∪ U := fun _ h => Or.inr (Or.inr h)
  have h₁ := collect_outside p _ z h ha hc
  have hd : 1 ≤ d := by
    obtain ⟨j,_⟩ := direction (b := c) (by intro e; rw [e, sign_blank] at h; norm_num at h)
    exact Nat.zero_lt_of_lt j.isLt
  refine le_trans (p.gain_mono T (Set.subset_union_right (s := U))) ?_
  rw [p.gain_chain]
  apply Nat.add_le_add_left
  apply h₁.trans
  rw [overhead, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (show 4 ≤ 4*d+1 by omega)).trans
    (Nat.le_add_left _ _))

variable [FiniteDimensional 𝕜 H] {δ : ℝ} {L : ProjectiveLift (BooleanFunction n) 𝕜 H δ}

theorem Realizes.parity_loss (h : Realizes L p) (hd : δ ≤ 1/2)
    (T : Pool n) (z : BitString n → Labels) {r : ℕ}
    (hr : ∀ f ∈ post z, p.singleGain T f ≤ r) :
    2*p.gain T (Set.range (wire z)) ≤ 47*r + 1000*(overhead 24*b) := by
  refine (Nat.mul_le_mul_left 2 (p.gain_mono T (wires_le z))).trans ?_
  exact h.loss hd T (parities z) (point z) (line z) r (overhead 24*b)
    (test_sub z) (line_sub z) (fun _ _ => test_line z)
    (fun _ => line_cost T z hr) (fun _ _ => outside_cost T z)

end QGCT.Contextual
