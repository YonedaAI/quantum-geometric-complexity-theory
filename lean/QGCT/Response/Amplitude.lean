module

public import QGCT.Response.Transfer

/-!
# A matrix coefficient on the original word Hilbert space

Use unnormalised vectors with one amplitude in each positive length
sector. The generating function is the transition amplitude of the
commutator. The norm of either vector is independent of the verifier.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open QGCT.Uniform QGCT.Uniform.Level Filter
open scoped Topology Classical ENNReal InnerProductSpace ComplexConjugate

namespace QGCT.Response

/-- Failure of every trial on the sector of energy |x|^2. -/
def noClick (v : Reading) : Reading where
  value x := (1-v.value x)^x.length^2
  lo x := pow_nonneg (sub_nonneg.mpr (v.hi x)) _
  hi x := pow_le_one₀ (sub_nonneg.mpr (v.hi x)) (sub_le_self _ (v.lo x))

variable {e : Pairs} (he : Preserves e) (b : Bool)

def amplitude (e : Pairs) (b : Bool) (z : ℂ) (x : Word) :=
  if x ∈ Set.range (fun n => e (n,b)) then z^(x.length^2) else 0

include he in
theorem on_port (n : ℕ) (z : ℂ) : amplitude e b z (e (n,b)) = z^energy n := by
  rw [amplitude,ite_eq_left (by exact ⟨n,rfl⟩),he,energy]

theorem off_port {x : Word} (h : x ∉ Set.range (fun n => e (n,b))) (z : ℂ) :
    amplitude e b z x = 0 := ite_eq_right h

include he in
theorem square_summable {z : ℂ} (hz : ‖z‖ < 1) :
    Memℓp (amplitude e b z) 2 := by
  apply memℓp_gen
  rw [← (port_injective e b).summable_iff (fun x hx => by simp [off_port b hx])]
  have ht := summable_geometric_of_lt_one (norm_nonneg z) hz
  simp only [Function.comp_def,on_port he b,norm_pow]
  norm_num
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ ht
  intro i
  rw [← pow_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) hz.le (by have := energy_ge i; omega)

def ket {z : ℂ} (hz : ‖z‖ < 1) (he : Preserves e) (b : Bool) : Hilbert :=
  ⟨amplitude e b z,square_summable he b hz⟩

theorem ket_inner {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (he : Preserves e) (b : Bool) :
    ⟪ket hw he b,ket hz he b⟫_ℂ = ∑' n, (z * conj w)^energy n := by
  rw [lp.inner_eq_tsum,← (port_injective e b).tsum_eq]
  · refine tsum_congr fun i => ?_
    change ⟪amplitude e b w (e (i,b)),amplitude e b z (e (i,b))⟫_ℂ = _
    rw [on_port he,on_port he,RCLike.inner_apply,map_pow,mul_pow]
  intro x hx
  by_contra hn
  apply hx
  change ⟪amplitude e b w x,amplitude e b z x⟫_ℂ = 0
  rw [off_port b hn,inner_zero_left]

theorem matrix_element (v : Reading) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (he : Preserves e) :
    ⟪ket hw he false,(noClick v).commutator e (ket hz he true)⟫_ℂ =
      traceSignal e v (z * conj w) := by
  rw [lp.inner_eq_tsum,← (port_injective e false).tsum_eq]
  · refine tsum_congr fun i => ?_
    rw [Reading.at_word,swap_apply]
    change ⟪amplitude e false w (e (i,false)),
      ((_ - _:ℝ):ℂ) * amplitude e true z (e (i,true))⟫_ℂ = term _ _ _
    rw [on_port he,on_port he,RCLike.inner_apply,map_pow,mul_assoc,← mul_pow]
    simp only [term,contrast,quietMass,noClick,he i true,he i false,energy,Bool.not_false]
  intro x hx
  by_contra hn
  apply hx
  change ⟪amplitude e false w x,_⟫_ℂ = 0
  rw [off_port false hn,inner_zero_left]

theorem realized (v : Reading) {u : ℂ} (hu : ‖u‖ < 1) (he : Preserves e) :
    ∃ (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1), z * conj w = u ∧
      ⟪ket hw he false,(noClick v).commutator e (ket hz he true)⟫_ℂ = traceSignal e v u := by
  let r := (1 + ‖u‖)/2
  have hr : ‖u‖ < r := by unfold r; linarith
  have hp : 0 < r := (norm_nonneg _).trans_lt hr
  have hw : ‖(r:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]; unfold r; linarith
  have hz : ‖u/(r:ℂ)‖ < 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_lt_one hp]
    exact hr
  have h : u/(r:ℂ) * conj (r:ℂ) = u := by
    rw [Complex.conj_ofReal,div_mul_cancel₀ _ (by exact_mod_cast hp.ne')]
  exact ⟨_,_,hz,hw,h,(matrix_element v hz hw he).trans (congrArg _ h)⟩

end QGCT.Response
