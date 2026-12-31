module

public import QGCT.Comparison.Alternatives
public import QGCT.Response.Contrast
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Constant propagation on the full address space

The port flip on nonempty addresses changes only the first bit.
Every compatible comparison is available at infinitely many
addresses, so its contribution survives compact perturbations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

namespace QGCT.Comparison

def ports : Pairs where
  toFun p := p.2 :: word p.1
  inj' := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    obtain ⟨hb,hi⟩ := List.cons.inj h
    exact Prod.ext (word_injective hi) hb

@[simp] theorem port (i : ℕ) (b : Bool) : ports (i,b) = b :: word i := rfl

theorem flip (w : Word) (b : Bool) : swap ports (b :: w) = (!b) :: w := by
  simpa only [port,word_index] using swap_apply ports (index w) b

@[simp] theorem empty : swap ports [] = [] := by
  apply swap_fixed
  rintro ⟨⟨i,b⟩,h⟩
  simp at h

theorem flip_length (w : Word) : (swap ports w).length = w.length := by
  cases w <;> simp [flip]

theorem flip_poly : ComputableInPolyTime (swap ports) encBits encBits := by
  let g := fun w : Word => if w.length = 0 then [] else (!(w.getD 0 false)) :: w.tail
  have he : ⇑(swap ports) = g := by
    funext w
    cases w <;> simp [g,flip]
  rw [he]
  polytime [g]

@[simp] theorem src_false (w : Word) : src (false :: w) = left w := by simp [src]
@[simp] theorem src_true (w : Word) : src (true :: w) = right w := by simp [src]

theorem score_fixed (s : Bool) (w : Word) : strength s (swap ports w) = strength s w := by
  cases w <;> simp [strength,flip]

theorem clock_injective (x y : Word) (k : ℕ) :
    Function.Injective (fun t => index (encode x y k t)) := by
  intro t u h
  simpa only [word_index,time_code] using congrArg (fun i => time (word i)) h

theorem escape (x y : Word) (k : ℕ) :
    Tendsto (fun t => index (encode x y k t)) atTop atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact (clock_injective x y k).tendsto_cofinite

theorem norm_upper (f : Reading) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ w : Word, |f.value (true :: w) - f.value (false :: w)| ≤ a) :
    ‖f.commutator ports‖ ≤ a := by
  apply ContinuousLinearMap.opNorm_le_bound _ ha
  intro v
  rw [← exchange_norm ports v,← Real.norm_of_nonneg ha,← norm_smul]
  refine lp.norm_mono (by norm_num) fun x => ?_
  rw [Reading.at_word,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  change _ ≤ ‖a • exchange ports v x‖
  rw [norm_smul,Real.norm_of_nonneg ha,exchange_apply]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rcases x with _|⟨b,w⟩
  · simpa using ha
  rw [flip]
  cases b
  · exact h w
  rw [abs_sub_comm]
  exact h w

theorem lower (f : Reading) {x y : Word} {k : ℕ} {a : ℝ}
    (h : ∀ᶠ t in atTop, let w := encode x y k t
      a ≤ |f.value (false :: w) - f.value (true :: w)|) :
    a ≤ essential (f.commutator ports) := by
  by_contra! hl
  obtain ⟨t,ht,hh⟩ := (h.and ((escape x y k).eventually
    (f.pairs_of_essential_lt ports hl))).exists
  simp only [port,word_index] at hh
  exact hh.not_ge ht

end QGCT.Comparison
