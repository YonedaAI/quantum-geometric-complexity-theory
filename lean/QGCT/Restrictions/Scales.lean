module

public import QGCT.Restrictions.Schedule

/-!
# An explicit finite input threshold for the multiscale construction
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Restrictions

open Cuts Locality Masking Moments
open Masking.Rigidity

variable {n m k r d : ℕ}

variable {L : ℕ}

def boundary (r L : ℕ) := L*r * (r*L^2)^L

theorem schedule (hr : 0 < r) (hl : 2 ≤ L) (hu : L ≤ 2^r) (hn : boundary r L ≤ n) :
    ∃ S : Schedule r L, S.Fast n := by
  let D := r*(L:ℝ)^2
  have hd : 2 ≤ D := by
    have hh : 2 ≤ r*L^2 :=
      hl.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) L).trans
        (Nat.le_mul_of_pos_left _ hr))
    unfold D
    exact_mod_cast hh
  have hd' : 1 ≤ D := by linarith
  have hp : 0 < D := by linarith
  let t (i : Fin L) := 1 / D^(i.val+1)
  have hv (i : Fin L) : 0 ≤ t i := by unfold t; positivity
  have hh (i : Fin L) : t i ≤ 1/2 := by
    unfold t
    exact one_div_le_one_div_of_le (by norm_num)
      (hd.trans (le_self_pow₀ hd' (Nat.succ_ne_zero _)))
  have hs {i j : Fin L} (h : i < j) : D * t j ≤ t i := by
    have hu : i.val+1 ≤ j.val := h
    unfold t
    rw [pow_succ D j.val,← mul_div_assoc,mul_comm (D^j.val),mul_div_mul_left _ _ hp.ne']
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hd' hu)
  let S : Schedule r L := ⟨fun i => onAxes r hr (hv i) (hh i),t,
    fun i => rate hr (hv i) (hh i),by omega,hu,fun h => hs h⟩
  refine ⟨S,fun i => ?_⟩
  change (L:ℝ)*r ≤ n*(1/D^(i.val+1))
  rw [mul_one_div,le_div_iff₀ (by positivity)]
  have he : (L:ℝ)*r*D^L ≤ n := by unfold D; exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd' i.isLt) (by positivity)).trans he

namespace Schedule

variable (S : Schedule r L)

def choice : Law (Fin L) :=
  @Law.uniform _ _ ⟨⟨0,S.length⟩⟩

theorem choice_mean (f : Fin L → ℝ) : S.choice.mean f = (∑ i, f i)/(L:ℝ) := by
  let : Nonempty (Fin L) := ⟨⟨0,S.length⟩⟩
  simpa only [choice,Fintype.card_fin] using uniform_mean f

theorem mean (d : ℕ) {g : BooleanFunction r} (hg : balanced g) :
    S.choice.mean (fun i => response (S.μ i) d g) ≤ 3/L := by
  rw [choice_mean]
  exact div_le_div_of_nonneg_right (S.sum d hg) (Nat.cast_nonneg _)

theorem fast_mean (h : S.Fast n) (g : BooleanFunction r) :
    S.choice.mean (fun i => response (S.μ i) n g) ≤ 2/L := by
  apply Law.le_const
  intro i
  rw [le_div_iff₀ (show (0:ℝ)<L by exact_mod_cast S.length),mul_comm]
  exact (S.rate i).large (by positivity) (h i) (by exact_mod_cast S.space) _

end Schedule

end QGCT.Restrictions
