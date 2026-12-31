module

public import QGCT.Cuts.Subset

/-!
# Uniformity of the restricted sample at a fixed size
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

variable {X : Type*} [DecidableEq X] {U M B D : Finset X} {x : X}
variable {F : Finset (Finset X)} {v : Finset X → ℝ} {δ : ℝ}

variable [Fintype X] {R : Finset X}

def layer (R : Finset X) (i : ℕ) (g : Finset X → ℝ) :=
  (∑ A ∈ powersetCard i R, g A)/(R.card.choose i:ℝ)

omit [DecidableEq X] [Fintype X] in
theorem layer_self (R : Finset X) (g : Finset X → ℝ) :
    layer R R.card g = g R := by simp [layer]

omit [DecidableEq X] [Fintype X] in
theorem layer_zero (R : Finset X) (g : Finset X → ℝ) :
    layer R 0 g = g ∅ := by simp [layer]

omit [DecidableEq X] [Fintype X] in
theorem partition_sum {α : Type*} [Fintype α] (μ : Law α)
    (Y : α → Finset X) (h : ∀ a, Y a ⊆ R) (i : ℕ) (g : Finset X → ℝ) :
    μ.mean (fun a => if (Y a).card = i then g (Y a) else 0) =
      ∑ A ∈ powersetCard i R, g A * μ.prob (fun a => Y a = A) := by
  simp only [Law.prob,← Law.scale]
  rw [← μ.sum (powersetCard i R) (fun A a => g A * @ite ℝ (Y a = A) (Classical.propDecidable _) 1 0)]
  apply congrArg μ.mean
  funext a
  by_cases he : (Y a).card = i
  · have ht : Y a ∈ powersetCard i R := mem_powersetCard.mpr ⟨h a,he⟩
    rw [sum_eq_single_of_mem (Y a) ht]
    · simp [he]
    intro B _ hn
    simp [Ne.symm hn]
  rw [ite_eq_right he]
  symm
  apply sum_eq_zero
  intro B hb
  have hn : Y a ≠ B := fun eq => he (eq ▸ (mem_powersetCard.mp hb).2)
  simp [hn]

theorem level_sum (ν : Law Bool) (R : Finset X) (i : ℕ) (g : Finset X → ℝ) :
    (coins X ν).mean (fun b => if (R ∩ randomSet b).card = i then g (R ∩ randomSet b) else 0) =
      (∑ A ∈ powersetCard i R, g A) * weight (ν.wt true) R.card i := by
  rw [partition_sum _ _ (R := R) (fun _ => inter_subset_left),sum_mul]
  apply sum_congr rfl
  intro A ha
  obtain ⟨hs,he⟩ := mem_powersetCard.mp ha
  rw [trace_probability ν hs,he]

theorem level_size (ν : Law Bool) (R : Finset X) (i : ℕ) :
    (coins X ν).prob (fun b => (R ∩ randomSet b).card = i) = binom (ν.wt true) R.card i := by
  unfold Law.prob
  refine Eq.trans ?_ ((level_sum ν R i (fun _ => 1)).trans ?_)
  · apply congrArg (coins X ν).mean
    funext b
    split <;> simp_all
  simp [binom,card_powersetCard]

theorem layer_sum (ν : Law Bool) {i : ℕ} (hi : i ≤ R.card) (g : Finset X → ℝ) :
    binom (ν.wt true) R.card i * layer R i g =
      (coins X ν).mean (fun b => if (R ∩ randomSet b).card = i then g (R ∩ randomSet b) else 0) := by
  rw [level_sum,binom,layer]
  have h : (R.card.choose i:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  field_simp

end QGCT.Cuts
