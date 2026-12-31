module

public import QGCT.Masking.QueryWitnessSpan

/-!
# Putting the feature span into query space

The normalized feature column embeds linearly and injectively in the
workspace of a concrete coherent experiment. Its average squared
overlap is exactly isotropic on that embedded subspace.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Witness

open Fingerprint

variable {n t : ℕ}

abbrev Work (n t : ℕ) := Space n (Bool × (masks n t))

def embed (n t : ℕ) : (masks n t → ℂ) →ₗ[ℂ] Work n t where
  toFun x := pack fun j => (normal (masks n t):ℂ) • x j • rest n
  map_add' x y := by
    simp only [Pi.add_apply,add_smul,smul_add]
    rfl
  map_smul' c x := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply]
    simp_rw [smul_comm (normal (masks n t):ℂ) c]
    rfl

theorem masks_inhabited (n t : ℕ) : Nonempty (masks n t) := ⟨∅,by simp [masks]⟩

theorem embed_injective (n t : ℕ) : Function.Injective (embed n t) := by
  have := masks_inhabited n t
  have hp : (normal (masks n t):ℂ) ≠ 0 := by unfold normal; positivity
  have hu : rest n ≠ 0 := norm_ne_zero_iff.mp (by rw [rest_norm]; exact one_ne_zero)
  intro x y h
  funext i
  exact smul_left_injective ℂ hu (smul_right_injective _ hp
    (congrArg (fun z => fiber z i) h))

def states (n t : ℕ) (f : BooleanFunction n) : Work n t := embed n t (column t f)

theorem states_reach (n t : ℕ) :
    Reaches (bitOracle (Bool × (masks n t))) t (states n t) := by
  have := masks_inhabited n t
  exact reaches (J := masks n t) Subtype.val (fun i => (mem_filter.mp i.property).2)

theorem isotropic (x : masks n t → ℂ) :
    (#(masks n t):ℝ) * (∑ f, ‖inner ℂ (embed n t x) (states n t f)‖^2) =
      Fintype.card (BooleanFunction n) * ‖embed n t x‖^2 := by
  have := masks_inhabited n t
  let c := normal (masks n t)
  let y := embed n t x
  let a (j : masks n t) := inner ℂ (fiber y j) (rest n)
  have he (f) : inner ℂ (embed n t x) (states n t f) =
      (c:ℂ) * ∑ j : masks n t, a j * character f j.val := by
    change inner ℂ (pack (fiber y)) (state (J := masks n t) Subtype.val f) = _
    rw [state,pack_inner,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [inner_smul_right,inner_smul_right,mul_comm (character _ _)]
  have ha (j) : ‖a j‖ = ‖fiber y j‖ := by
    change ‖inner ℂ ((c:ℂ) • x j • rest n) (rest n)‖ = ‖(c:ℂ) • x j • rest n‖
    rw [inner_smul_left,inner_smul_left,inner_self_eq_norm_sq_to_K]
    simp [rest_norm,norm_smul]
  rw [← Fintype.card_coe (masks n t)]
  simp only [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← mul_sum,
    Fingerprint.parseval (S := fun j : masks n t => j.val) Subtype.val_injective,ha]
  rw [← mul_assoc,show _ * c^2 = (1:ℝ) from normal_sq _,one_mul,← pack_norm]
  rfl

end Coherent.Witness

end QGCT.Masking
