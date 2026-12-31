module

public import QGCT.Resilience.Record

/-!
# The exact dimension for each tolerance including complete erasure
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Resilience

open Matrix QGCT.Holography
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
variable {A W I J E : Type*} [Fintype A] [Fintype W] [Fintype I] [Fintype E]

open TensorPricing
variable [DecidableEq I] [Nonempty I] {F : J → I → Bool} {U : Finset J}
  {V : E → Matrix A I ℂ} {ε : ℝ}

/-- Even a completely erased nonempty code needs one accessible dimension. -/
def demand (ε : ℝ) (r : ℕ) := max 1 ⌈(1 - ε) * (r:ℝ)⌉₊

theorem demand_pos (ε : ℝ) (r : ℕ) : 0 < demand ε r := Nat.succ_le_iff.mp (le_max_left 1 _)

theorem demand_le (he : 0 ≤ ε) {r : ℕ} (hr : 0 < r) : demand ε r ≤ r := by
  refine max_le hr (Nat.ceil_le.mpr ?_)
  nlinarith [show (0:ℝ) ≤ r by positivity]

theorem single (he : 0 ≤ ε) : demand ε 1 = 1 :=
  le_antisymm (demand_le he Nat.one_pos) (demand_pos _ _)

theorem pos_rank (h : Encodes V) : 0 < (cut V).rank := by
  apply Triangle.rank_pos_of_ne_zero
  intro hz
  obtain ⟨i⟩ := ‹Nonempty I›
  have hv (e : E) : V e = 0 := by
    ext a j
    exact congrArg (fun M : Matrix A (E × I) ℂ => M a (e,j)) hz
  have hp := h.profile_trace i
  simp [profile,hv,Matrix.trace] at hp

theorem necessary (h : Encodes V) (hu : DistinctOn F U)
    {B : Finset J → Matrix A A ℂ} (he : loss V F U B ≤ ε * Fintype.card I) :
    demand ε (Fintype.card I) ≤ (cut V).rank :=
  max_le (pos_rank h) (Nat.ceil_le.mpr (capacity h hu B he).1)

theorem attain (hu : DistinctOn F U) (he : 0 ≤ ε) :
    ∃ g : I → Fin (demand ε (Fintype.card I)), Function.Surjective g ∧
      ∃ B, loss (record g) F U B ≤ ε * Fintype.card I := by
  let d := demand ε (Fintype.card I)
  have hn : Nonempty (Fin d) := ⟨⟨0,demand_pos _ _⟩⟩
  have hd : Fintype.card (Fin d) ≤ Fintype.card I := by
    rw [Fintype.card_fin]
    exact demand_le he Fintype.card_pos
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le hd
  have hg := Function.invFun_surjective t.injective
  obtain ⟨B,hB⟩ := (realizes hu hg).1
  refine ⟨_,hg,B,?_⟩
  rw [hB,Fintype.card_fin]
  have h : (1-ε) * Fintype.card I ≤ (d:ℝ) :=
    Nat.ceil_le.mp (le_max_right _ _)
  linarith
end QGCT.Resilience
