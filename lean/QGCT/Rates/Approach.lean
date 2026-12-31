module

public import QGCT.Rates.Directions

/-!
# One logarithmic axis for a finite collection of sampling rates
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter QGCT.Jets
open scoped Topology Classical

namespace QGCT.Rates


open Real

structure Primitive (g : ℕ → ℝ) : Prop where
  pos : ∀ k, 0 < g k
  unique : ∀ {k l a b : ℕ}, 0 < a → 0 < b → g k ^ a = g l ^ b → k = l ∧ a = b

variable {g : ℕ → ℝ} (D : ℕ)

def modes (g : ℕ → ℝ) (i : ℕ) :=
  g (offset D i) ^ ((rate D i).val+1)

theorem mode_unique (h : Primitive g) : Function.Injective (modes D g) := by
  intro i j he
  obtain ⟨hk,ha⟩ := h.unique (Nat.succ_pos _) (Nat.succ_pos _) he
  simpa only [unpack] using congrArg₂ index (Fin.ext (Nat.succ.inj ha)) hk

theorem mode_lt (h : Ladder g) (i : ℕ) : modes D g i < 1 :=
  pow_lt_one₀ (h.lo _) (h.hi _) (Nat.succ_ne_zero _)

theorem mode_pos (h : Primitive g) (i : ℕ) : 0 < modes D g i := pow_pos (h.pos _) _

theorem mode_limit (h : Ladder g) : Tendsto (modes D g) atTop (𝓝 1) := by
  have ht := (h.limit.comp (offset_limit D)).pow (D+1)
  rw [one_pow] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
  · exact fun i => pow_le_pow_of_le_one (h.lo _) (h.hi _).le (rate D i).isLt
  exact fun i => (mode_lt D h i).le

def reflected (g : ℕ → ℝ) (i : ℕ) := 1 - -log (modes D g i)

theorem discrete (h : Ladder g) (u : Primitive g) : Approach (reflected D g) := by
  constructor
  · intro i j he
    apply mode_unique D u
    apply log_injOn_pos (mode_pos D u i) (mode_pos D u j)
    unfold reflected at he
    linarith
  · intro i
    exact sub_lt_self _ (neg_pos.mpr (log_neg (mode_pos D u i) (mode_lt D h i)))
  have ht := ((mode_limit D h).log one_ne_zero).neg.const_sub 1
  rw [log_one,neg_zero,sub_zero] at ht
  exact ht

def axis (h : Ladder g) (u : Primitive g) : Axis :=
  { reflectAxis (fun i => -log (modes D g i))
      (fun i => (neg_pos.mpr (log_neg (mode_pos D u i) (mode_lt D h i))).le)
      (reflected D g) (discrete D h u) 1 (by intro i; simp [reflected]) with
    direction := fun _ => direction D g
    unit := fun _ => bounded D h }

end QGCT.Rates
