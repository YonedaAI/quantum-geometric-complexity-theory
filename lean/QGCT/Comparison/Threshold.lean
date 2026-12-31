module

public import QGCT.Comparison.Weights

/-!
# A single-operator threshold for uniform complexity

Every legal comparison admits arbitrarily many paddings. As a
result a norm-one signal cannot be lowered by a compact perturbation.
For a language in the indicated class the ordinary norm is strictly
less than one. No decidability assumption on the language is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

namespace QGCT.Comparison

open QGCT.Response
open scoped Topology

def Correct (A : Set Word) (x : Word) (r : ℝ) :=
  (x ∈ A → weight x.length ≤ r) ∧ (x ∉ A → r = 0)

def reports (A : Set Word) (f : Reading) (w : Word) :=
  Correct A (left w) (f.value (false :: w)) ∧ Correct A (right w) (f.value (true :: w))

structure Reliable (A : Set Word) (f : Reading) : Prop where
  safe : ∀ w : Word, f.value (false :: w) = f.value (true :: w) ∨ reports A f w
  ready : ∀ (x y : Word) (k : ℕ), ∀ᶠ t in atTop, reports A f (encode x y k t)

def observe (v : Reading) : Reading where
  value w := v.value (src w)
  lo _ := v.lo _
  hi _ := v.hi _

variable {A : Set Word} {v f : Reading} {s : Bool}

theorem reliable (hv : Faithful A v) : Reliable A (observe v) := by
  have h (w : Word) : reports A (observe v) w := by
    simp only [reports,observe,src_false,src_true]
    exact ⟨hv _,hv _⟩
  exact ⟨fun w => Or.inr (h w),fun _ _ _ => Eventually.of_forall fun _ => h _⟩

theorem Reliable.small (hf : Reliable A f) {w : Word} (hx : 1 ≤ (left w).length)
    (hy : 1 ≤ (right w).length) (he : left w ∈ A ↔ right w ∈ A) :
    |f.value (true :: w) - f.value (false :: w)| ≤ 1/2 := by
  rcases hf.safe w with h|⟨hl,hr⟩
  · rw [h,sub_self,abs_zero]; norm_num
  by_cases ha : left w ∈ A
  · have hu := (weight_mono hx).trans (hl.1 ha)
    have hv := (weight_mono hy).trans (hr.1 (he.mp ha))
    norm_num [weight] at hu hv
    rw [abs_sub_le_iff]
    constructor <;> linarith only [hu,hv,f.hi (false :: w),f.hi (true :: w)]
  rw [hl.2 ha,hr.2 (mt he.mpr ha),sub_zero,abs_zero]
  norm_num

theorem Reliable.gap (hf : Reliable A f) (he : Easy s A) :
    ‖probe s f‖ < 1 := by
  obtain ⟨k,hk⟩ := he.agree
  apply lt_of_le_of_lt _ (max_lt (weight_lt k) (show (1:ℝ)/2 < 1 by norm_num))
  apply upper s f (le_max_of_le_left (weight_nonneg _))
  intro w
  rcases le_or_gt (score s w) k with h|h
  · exact le_max_of_le_left ((mul_le_of_le_one_right (weight_nonneg _) (f.difference_le _ _)).trans
      (weight_mono h))
  have hc := accepted (Nat.zero_le _ |>.trans_lt h)
  have hl : 1 ≤ score s w := Nat.zero_le _ |>.trans_lt h
  have hb := hf.small (hl.trans hc.2.1) (hl.trans hc.2.2.1) (hk _ _ (hc.down h.le))
  exact le_max_of_le_right ((mul_le_of_le_one_left (abs_nonneg _) (weight_lt _).le).trans hb)

theorem Reliable.unit (hf : Reliable A f) (hn : ¬Easy s A) :
    essential (probe s f) = 1 := by
  refine le_antisymm ((essential_le_norm _).trans (probe_le _ _)) ?_
  have h (k : ℕ) : weight k * weight k ≤ essential (probe s f) := by
    obtain ⟨x,hx,y,hy,hc⟩ := split hn k
    apply comparison_lower s f hc
    filter_upwards [hf.ready x y k] with t ht
    simp only [reports,left_code,right_code] at ht
    dsimp
    rw [ht.2.2 hy,sub_zero]
    exact le_trans ((weight_mono hc.2.1).trans (ht.1.1 hx)) (le_abs_self _)
  simpa only [one_mul] using le_of_tendsto (weight_limit.mul weight_limit)
    (Eventually.of_forall h)

theorem Reliable.ordinary (hf : Reliable A f) :
    ‖probe s f‖ = 1 ↔ ¬ Easy s A := by
  refine ⟨fun h he => (hf.gap he).ne h,fun hn => ?_⟩
  exact le_antisymm (probe_le _ _) ((hf.unit hn).symm.le.trans (essential_le_norm _))

theorem Reliable.essential (hf : Reliable A f) :
    QGCT.Uniform.essential (probe s f) = 1 ↔ ¬ Easy s A :=
  ⟨fun h he => ((essential_le_norm _).trans_lt (hf.gap he)).ne h, hf.unit⟩

theorem Reliable.strict (hf : Reliable A f) :
    ‖probe s f‖ < 1 ↔ Easy s A := by
  refine ⟨fun h => ?_,hf.gap⟩
  by_contra hn
  exact h.ne (hf.ordinary.mpr hn)

theorem poly (hv : Faithful A v) :
    A ∈ P encBits ↔ ‖probe false (observe v)‖ < 1 :=
  ((reliable hv).strict (s := false)).symm

theorem menu (hv : Faithful A v) :
    Advice A ↔ ‖probe true (observe v)‖ < 1 :=
  ((reliable hv).strict (s := true)).symm

end QGCT.Comparison
