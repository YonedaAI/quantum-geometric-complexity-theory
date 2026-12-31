module

public import QGCT.Intersection.Energy

/-!
# Separating the trace slack from the squared energy
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

open Contextual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {P Q D M S : End 𝕜 H} {δ η : ℝ}

theorem cross_short (hd : D.IsSymmetricProjection) (P Q : End 𝕜 H) :
    cross D P Q = tr (P*(Q*D)) := by
  rw [cross, ← mul_assoc P Q D,collapse hd,mul_assoc]

theorem through_short (hd : D.IsSymmetricProjection) (P Q : End 𝕜 H) :
    through D P Q = tr (Q*(D*(P*D))) := by
  rw [through, ← mul_assoc D Q D, ← mul_assoc P (D*Q) D, collapse hd,
    tr_comm _ D,← mul_assoc D P (D*Q), ← mul_assoc (D*P) D Q, tr_comm _ Q,mul_assoc D P D]

theorem part_form (P Q D : End 𝕜 H) :
    part P Q D = P*((D-(sharp:𝕜) • (1 : End 𝕜 H))*Q) := by
  simp only [part,sub_mul,smul_mul_assoc,one_mul,mul_sub,mul_smul_comm]

theorem part_trace (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (M : End 𝕜 H) :
    tr ((Q*(M*P))*(P*(M*Q))) = tr (Q*(M*(P*M))) := by
  rw [mul_assoc, ← mul_assoc (M*P) P _, mul_assoc M P P,hp.isIdempotentElem.eq,
    ← mul_assoc (M*P) M Q,collapse hq,tr_comm _ Q,mul_assoc M P M]

variable [FiniteDimensional 𝕜 H]

theorem part_energy (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hd : D.IsSymmetricProjection) :
    hs2 (part P Q D) = through D P Q - 2*sharp*cross D P Q + sharp^2*tr (P*Q) := by
  have hc : tr (Q*(D*P)) = cross D P Q := by
    rw [cross_short hd,← mul_assoc Q D P,tr_comm _ P]
  have hr : tr (Q*(P*D)) = cross D P Q := by
    rw [cross_symm hd hp hq,cross_short hd]
  rw [hs2_eq (part_flip hp hq hd),part_form,part_form,part_trace hp hq]
  simp only [mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,tr_sub,tr_smul]
  rw [hc,hr,through_short hd,tr_comm P Q]
  ring
end QGCT.Intersection
