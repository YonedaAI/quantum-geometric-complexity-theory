module

public import QGCT.Masking.QueryFreeRegular

/-!
# Inverse potentials for selecting a sparse weighted list

The potential evaluates an inverse on the original columns. A positive
shift moves the upper spectral bound. The potential decrease pays for
the squared inverse images of the same columns.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Sparsify

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A V Y : Module.End ℂ H} {δ : ℝ}

structure Pair (A V : Module.End ℂ H) : Prop where
  symm : A.IsSymmetric
  pos : ∀ x, 0 ≤ prob A x
  solve : ∀ x, A (V x) = x

theorem Pair.symm_inv (h : Pair A V) : V.IsSymmetric := by
  intro x y
  have he := h.symm (V x) (V y)
  rw [h.solve,h.solve] at he
  exact he.symm

theorem reverse_prob (h : ∀ x, A (V x) = x) (x : H) : prob V x = prob A (V x) := by
  rw [prob,prob,h,← inner_conj_symm x (V x),Complex.conj_re]

theorem Pair.pos_inv (h : Pair A V) (x : H) : 0 ≤ prob V x :=
  (h.pos (V x)).trans_eq (reverse_prob h.solve x).symm

def move (A : Module.End ℂ H) (δ : ℝ) := A + (δ:ℂ) • (1 : Module.End ℂ H)

theorem move_eval (A : Module.End ℂ H) (δ : ℝ) (x : H) :
    prob (move A δ) x = prob A x + δ*‖x‖^2 := by
  simp only [move,prob,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,
    inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

theorem move_apply (A : Module.End ℂ H) (δ : ℝ) (x : H) :
    move A δ x = A x + (δ:ℂ) • x := rfl

theorem Pair.move [FiniteDimensional ℂ H] (h : Pair A V) (hd : 0 < δ) :
    ∃ Y, Pair (Sparsify.move A δ) Y := by
  let T := Sparsify.move A δ
  have he : Function.Injective T := by
    intro x y hxy
    have hh : prob T (x-y) = 0 := by rw [prob,map_sub,hxy,sub_self,inner_zero_right,Complex.zero_re]
    unfold T at hh
    rw [move_eval] at hh
    have hp : ‖x-y‖^2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith [h.pos (x-y)] :
      δ*‖x-y‖^2 ≤ 0) hd
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-y)]))
  let e := LinearEquiv.ofBijective T ⟨he,LinearMap.injective_iff_surjective.mp he⟩
  exact ⟨e.symm.toLinearMap,
    h.symm.add (LinearMap.IsSymmetric.smul (Complex.conj_ofReal _) LinearMap.IsSymmetric.one),
    fun x => by rw [move_eval];exact add_nonneg (h.pos x) (by positivity),e.apply_symm_apply⟩

theorem Pair.decrease (h : Pair A V) (h' : Pair (Sparsify.move A δ) Y) (x : H) :
    δ * ‖Y x‖^2 ≤ prob V x - prob Y x := by
  have he := h.pos (V x - Y x)
  rw [prob,map_sub,inner_sub_right,inner_sub_left,inner_sub_left,h.solve,
    ← h.symm (V x) (Y x),h.solve,← inner_conj_symm (V x) x,
    ← inner_conj_symm (Y x) x] at he
  simp only [Complex.sub_re,Complex.conj_re] at he
  have ht := reverse_prob h'.solve x
  rw [move_eval] at ht
  unfold prob at *
  linarith only [he,ht]

theorem initial : Pair (1 : Module.End ℂ H) 1 := by
  refine ⟨LinearMap.IsSymmetric.one,fun x => ?_,fun _ => rfl⟩
  rw [prob,one_apply_eq_self,show (inner ℂ x x).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) x]
  exact sq_nonneg _

end Coherent.Sparsify

end QGCT.Masking
