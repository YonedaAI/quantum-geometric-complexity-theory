module

public import QGCT.Entropy.Experiment
public import QGCT.Entropy.TypesFamily

/-!
# Every finite entropy profile occurs asymptotically

The approximator is any submodular price for which just one singleton
is sufficiently expensive. The finite distribution, the number of
observations, and the accuracy are set before the price is chosen.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Finset Filter
open Real (logb)

namespace QGCT.Entropy

open Types

variable {Ω I : Type*} {β : I → Type*}

/-- Transposition of the index of a reading and the position in a word. -/
theorem word_joint (X : (i : I) → Ω → β i) (t : ℕ) (s : Set I) :
    Reads (fun i => word t (X i)) s (word t (joint X s)) := by
  intro a b
  constructor
  · intro h
    exact funext fun i => funext fun k => congrFun (congrFun h k) i
  · intro h
    exact funext fun k => funext fun i => congrFun (congrFun h i) k

variable [Fintype Ω] [Fintype I] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

/-- All subtuples share the same probability mass function. -/
def profile (μ : Ω → ℝ) (X : (i : I) → Ω → β i) (s : Set I) : ℝ :=
  entropyWith μ (joint X s)

/-- A single linear threshold forces the prescribed whole entropy vector
to arbitrary fixed accuracy, at any requested minimum scale. -/
theorem universal (μ : Ω → ℝ) (hm : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1)
    (X : (i : I) → Ω → β i) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ {n b D : ℕ} (p : SubmodPrice n b) (f : BooleanFunction n),
      K * (n+1) * (b+D) < p.value {f} → Simulates p (profile μ X) ε D := by
  have : Nonempty Ω := by
    by_contra! hx
    simp at hs
  obtain ⟨k,hk⟩ := (eventually_approximate μ hm hs (joint X) (half_pos he)).exists
  let a := Fintype.card (Samples μ k)
  have ha : 0 < a := Fintype.card_pos
  have ht : Tendsto (fun t : ℕ => (t : ℝ) * a) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by exact_mod_cast ha)
  have hj : ∀ᶠ t : ℕ in atTop, 4 / ((t : ℝ)*a) < ε/2 :=
    ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop ht).eventually_lt_const (half_pos he)
  obtain ⟨t,hu,ht',ht''⟩ := (hk.and ((eventually_gt_atTop (0 : ℕ)).and hj)).exists
  let Z := fun i (x : Samples μ k) => X i x.1
  refine experiment (fun i => word t (Z i)) (fun s => word t (joint Z s)) (word_joint Z t)
    (fun s => balanced t _) (profile μ X) (t*a) (Nat.mul_pos ht' ha) ?_ ?_
  · rw [Nat.cast_mul]; exact ht''
  · intro s
    rw [Nat.cast_mul]
    exact hu s

/-- The attainable large profiles, with an explicit quantifier on the input
length. In particular there is no restriction to random prices. -/
def Superlinear (P : (n : ℕ) → (b : ℕ) → SubmodPrice n b → Prop) : Prop :=
  ∀ L : ℕ, ∃ (n b : ℕ) (p : SubmodPrice n b) (f : BooleanFunction n),
    0 < b ∧ P n b p ∧ L*(n+1)*b < p.value {f}

theorem all_profiles {P : (n : ℕ) → (b : ℕ) → SubmodPrice n b → Prop}
    (hp : Superlinear P)
    (μ : Ω → ℝ) (hm : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1)
    (X : (i : I) → Ω → β i) {ε : ℝ} (he : 0 < ε) (D : ℕ) :
    ∃ (n b : ℕ) (p : SubmodPrice n b), 0 < b ∧ P n b p ∧ Simulates p (profile μ X) ε (D*b) := by
  obtain ⟨K,hK⟩ := universal μ hm hs X he
  obtain ⟨n,b,p,f,hb,hp,hf⟩ := hp (K*(D+1))
  refine ⟨n,b,p,hb,hp,hK p f ?_⟩
  exact lt_of_eq_of_lt (by ring) hf

end QGCT.Entropy
