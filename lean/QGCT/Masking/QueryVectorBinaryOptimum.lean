module

public import QGCT.Masking.QueryVectorLiftCount
public import QGCT.Langlands.ArithmeticInvolution

/-!
# Exact binary uniform-transport distance from the identity
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}
namespace Fiber


open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix

variable {I L W : Type*} [Fintype W] [DecidableEq W]
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H

variable (t : CosetSection H)

local notation "V" => (Q → BitString n)


theorem lifted_uniform {f g : BooleanFunction n} (e : Equiv.Perm (BitString n))
    (he : ∀ x, f x = g (e x)) :
    UniformTransport h (scalar f) (scalar g) (basisPerm ℂ (lifted e)) := by
  have hh : basisPerm ℂ (lifted (I:=Q) e) = tensorGL (fun _ : Q => basisPerm ℂ e) := by
    apply Units.ext
    ext x y
    rw [basisPerm_val,tensorGL_val,twistedTensor_apply,basisMap_apply]
    simp only [basisPerm_val,basisMap_apply,Equiv.Perm.one_apply,prod_ite_zero,
      prod_const_one,mem_univ,forall_const,funext_iff]
    rfl
  rw [hh]
  intro d π γ
  have ht := induced_probe_transport h d e (f:=π ∘ scalar f) (g:=π ∘ scalar g)
    (fun x => congrArg π (show scalar f x = scalar g (e x) from funext fun _ => he x)) γ
  dsimp only at ht
  rw [← ht,inv_mul_cancel_right]

theorem binary_minimum (f g : BooleanFunction n) (U : GL V ℂ)
    (hu : UniformTransport h (scalar f) (scalar g) U) :
    (2^n)^H.index - (2^n-Noise.edits f g)^H.index ≤ 2*(U.val - 1).rank := by
  have hh := (label_support h hu).distance (Equiv.refl V)
  rw [Subgroup.index_eq_card,← Fintype.card_eq_nat_card,← lost,← basisMap_id (R:=ℂ) (X:=V)]
  convert hh using 1
  · congr 2
  · rfl

theorem binary_optimum {f g : BooleanFunction n} (e : Equiv.Perm (BitString n))
    (he : ∀ x, f x = g (e x)) :
    ∃ U : GL V ℂ, PreservesCopy U.val ∧ UniformTransport h (scalar f) (scalar g) U ∧
      2*(U.val - 1).rank = (2^n)^H.index - (2^n-Noise.edits f g)^H.index := by
  let d := CosetSection.chosen H
  have hh : InputAgreement h d d f g 0 := by
    rw [inputAgreement_iff_marked]
    intro S hS
    have hs : S=∅ := card_eq_zero.mp (by omega)
    exact ⟨e,fun x => ⟨he x,by simp [hs]⟩⟩
  obtain ⟨π,hπ,hg⟩ := hh.involutive h d d ∅ (by simp)
  have hp (x) : f x = g (π x) := by simpa only [hπ x] using (hg (π x)).1
  refine ⟨basisPerm ℂ (lifted π),?_,lifted_uniform h π hp,?_⟩
  · rw [basisPerm_val]
    exact preservesCopy_basisMap _
  rw [basisPerm_val,Subgroup.index_eq_card,← Fintype.card_eq_nat_card]
  exact lifted_rank f g π hπ (fun x => (hg x).2.2)

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
