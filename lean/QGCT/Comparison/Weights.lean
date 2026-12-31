module

public import QGCT.Comparison.Ports

/-!
# A fixed rational weighted flip

The operator sends every address to its partner with weight
k/(k+1). Both the destination and the unary integer k are polynomial
time functions of the address. A second effect f is the only part
of the experiment which depends on the language.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

namespace QGCT.Comparison

open scoped Topology InnerProductSpace

def weight (k : ℕ) : ℝ := 1 - 1/((k:ℝ)+1)

theorem weight_eq (k : ℕ) : weight k = (k:ℝ)/((k:ℝ)+1) := by
  unfold weight
  field_simp
  ring

theorem weight_nonneg (k : ℕ) : 0 ≤ weight k := by rw [weight_eq]; positivity

theorem weight_lt (k : ℕ) : weight k < 1 := sub_lt_self _ (by positivity)

@[simp] theorem weight_zero : weight 0 = 0 := by norm_num [weight]

theorem weight_mono : Monotone weight := by
  intro i j hij
  unfold weight
  gcongr

theorem weight_limit : Tendsto weight atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  unfold weight
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub ht

def filterReading (s : Bool) : Reading where
  value w := weight (strength s w)
  lo _ := weight_nonneg _
  hi _ := (weight_lt _).le

def generator (s : Bool) : Operator :=
  (filterReading s).observable.comp (evolution ports)

theorem generator_apply (s : Bool) (v : Hilbert) (x : Word) :
    generator s v x = weight (strength s x) * v (swap ports x) := rfl

theorem contractive (s : Bool) : ‖generator s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul,← exchange_norm ports v]
  exact lp.norm_mono (by norm_num) (fun x => (filterReading s).norm_entry x _)

theorem symmetric (s : Bool) : (generator s).toLinearMap.IsSymmetric := by
  intro v w
  simp only [ContinuousLinearMap.coe_coe,lp.inner_eq_tsum]
  rw [← (swap ports).tsum_eq (fun x => ⟪generator s v x,w x⟫_ℂ)]
  refine tsum_congr fun x => ?_
  simp only [generator_apply,score_fixed,swap_twice,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

variable (s : Bool) (f : Reading)

def gated : Reading where
  value w := weight (strength s w) * f.value w
  lo _ := mul_nonneg (weight_nonneg _) (f.lo _)
  hi w := (mul_le_of_le_one_left (f.lo w) (weight_lt _).le).trans (f.hi w)

def probe := f.bracket (generator s)

theorem probe_eq : probe s f = (gated s f).commutator ports := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext x
  rw [Reading.at_word]
  change generator s (f.observable v) x - f.observable (generator s v) x = _
  simp only [generator_apply,Reading.observable_apply,gated,score_fixed,Complex.ofReal_sub,
    Complex.ofReal_mul]
  ring

theorem probe_apply (v : Hilbert) (x : Word) :
    probe s f v x = ((weight (strength s x) *
      (f.value (swap ports x) - f.value x) : ℝ) : ℂ) * v (swap ports x) := by
  rw [probe_eq,Reading.at_word]
  simp only [gated,score_fixed,mul_sub]

theorem probe_le : ‖probe s f‖ ≤ 1 := by
  rw [probe_eq]
  exact Reading.commutator_norm _ _

theorem upper {a : ℝ} (ha : 0 ≤ a) (h : ∀ w : Word, weight (score s w) *
    |f.value (true :: w) - f.value (false :: w)| ≤ a) : ‖probe s f‖ ≤ a := by
  rw [probe_eq]
  apply norm_upper _ ha
  intro w
  simp only [gated,strength,List.tail_cons,← mul_sub,abs_mul,abs_of_nonneg (weight_nonneg _)]
  exact h w

theorem comparison_lower {x y : Word} {k : ℕ} {a : ℝ} (hc : Compatible s k x y)
    (h : ∀ᶠ t in atTop, let w := encode x y k t
      a ≤ |f.value (false :: w) - f.value (true :: w)|) :
    weight k * a ≤ essential (probe s f) := by
  rw [probe_eq]
  apply lower (x := x) (y := y) (k := k)
  filter_upwards [h,hc.complete] with t ht he
  simp only [gated,strength,List.tail_cons,he,← mul_sub,abs_mul,abs_of_nonneg (weight_nonneg _)]
  exact mul_le_mul_of_nonneg_left ht (weight_nonneg _)

end QGCT.Comparison
