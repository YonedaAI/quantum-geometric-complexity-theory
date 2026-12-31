module

public import QGCT.Resolution.Fixed

/-!
# An injective dyadic address in the middle third of a half turn
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor QGCT.Resolution

namespace QGCT.Chirality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def scale (j : ℕ) := Nat.log 2 (j+1)
def base (j : ℕ) := 2 ^ scale j
def tag (j : ℕ) := 2*(j+1)+1
def position (j : ℕ) : ℝ := tag j / (2 * (base j:ℝ))

theorem base_pos (j : ℕ) : 0 < base j := by unfold base; positivity

theorem scale_bounds (j : ℕ) : base j ≤ j+1 ∧ j+1 < 2*base j := by
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (j+1)
  rw [pow_succ',← scale,← base] at hh
  exact ⟨Nat.pow_log_le_self _ (by omega),hh⟩

theorem location (j : ℕ) : 1 < position j ∧ position j < 2 := by
  have hp : 0 < (base j:ℝ) := by exact_mod_cast base_pos j
  have hb := scale_bounds j
  have hl : 2 * base j < tag j := by unfold tag; omega
  have hh : tag j < 2 * (2 * base j) := by unfold tag; omega
  rw [position,one_lt_div (by positivity),div_lt_iff₀ (by positivity)]
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hh⟩

theorem scales {i j : ℕ} (h : tag i * base j = tag j * base i) : scale i ≤ scale j := by
  by_contra! hn
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hn)
  unfold base at h
  rw [hd,pow_add,pow_succ,show tag j * (2^scale j * 2 * 2^d) =
    (2 * (tag j * 2^d)) * 2^scale j by ring] at h
  have hh := Nat.eq_of_mul_eq_mul_right (by positivity) h
  unfold tag at hh
  omega

theorem distinct : Function.Injective position := by
  intro i j h
  have hi : 0 < (base i:ℝ) := by exact_mod_cast base_pos i
  have hj : 0 < (base j:ℝ) := by exact_mod_cast base_pos j
  rw [position,position,div_eq_div_iff (by positivity) (by positivity)] at h
  have he : tag i * base j = tag j * base i := by
    exact_mod_cast (show (tag i:ℝ) * base j = tag j * (base i:ℝ) by linarith)
  have hs := le_antisymm (scales he) (scales he.symm)
  have hb : base i = base j := congrArg (fun k => 2^k) hs
  rw [hb] at he
  have hh := Nat.eq_of_mul_eq_mul_right (base_pos j) he
  unfold tag at hh
  omega

end QGCT.Chirality
