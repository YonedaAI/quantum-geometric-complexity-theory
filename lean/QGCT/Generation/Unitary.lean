module

public import QGCT.Generation.Pair

/-!
# From a cyclic unitary action to a two-sided basis
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix Finset

namespace QGCT.Generation

open QGCT.Marked

variable {G W : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype W] [DecidableEq W] (S : G → Matrix W W ℂ) (v : W → ℂ)

structure Regular : Prop where
  zero : S 0 = 1
  add : ∀ i j, S (i+j) = S i * S j
  adjoint : ∀ i, (S i)ᴴ = S (-i)
  card : Fintype.card W = Fintype.card G
  cyclic : (columns S v).rank = Fintype.card W

omit [AddCommGroup G] [DecidableEq G] [Fintype G] [DecidableEq W] in
theorem squeeze (i : G) : pin v * S i * pin v = value v (S i) • pin v := by
  rw [pin,vecMulVec_mul,vecMulVec_mul_vecMulVec,value,dotProduct_mulVec]
  ext a b
  simp only [Matrix.smul_apply,vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable {S v}

theorem Regular.realized (h : Regular S v) :
    ∃ T : Table G W, T.flow = S ∧ T.pin = pin v ∧ T.moment = fun i => value v (S i) := by
  obtain ⟨L,hL,hL'⟩ := inverse (columns S v) h.card h.cyclic
  obtain ⟨R,hR,hR'⟩ := inverse (rows S v) h.card.symm
    (by rw [dual_rank S v h.adjoint,h.cyclic,h.card])
  let T : Table G W := {
    flow := S
    pin := pin v
    zero := h.zero
    add := h.add
    moment := fun i => value v (S i)
    squeeze := squeeze S v
    score := extract L R
    delta := by
      intro i j
      rw [factor]
      change L * (columns S v * Matrix.single i j (1 : ℂ) * rows S v) * R = _
      rw [← Matrix.mul_assoc L,← Matrix.mul_assoc L,hL',one_mul,Matrix.mul_assoc,hR,mul_one]
    complete := by
      intro A
      simp_rw [factor S v]
      exact restore _ _ _ _ _ hL hR' }
  exact ⟨T,rfl,rfl,rfl⟩

end QGCT.Generation
