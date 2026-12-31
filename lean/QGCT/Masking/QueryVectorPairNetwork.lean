module

public import QGCT.Masking.QueryVectorResidual

/-!
# Equidistant families for least residual network price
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

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A W : ℕ → ℕ} {u a : ℝ}

variable {D : ℕ → ℕ}

variable {r : ℕ} {φ : BitString j → BitString n}
    {L : Set (BooleanFunction j)} {π : BooleanFunction j} {U : Payload j}
    {T : BitString d → Payload j} {J : Encoder n j}

open QGCT.TensorPricing

variable {X : Type*} [PseudoMetricSpace X] (s t : X)

theorem SpaceOf.pair_price (h : SpaceOf J.embed (decoders j (2^(j-1)) k) k r T)
    (hj : 0<j) (a b : BitString d) (q : Mode) (Y : BitString n → BitString m)
    (hY : 7*q.cost (coordinates Y)+6*(n+1) ≤ k) :
    IsLeast (residual s t r
      (binary (J.write (T a)) - binary (J.write (T b))) (binary Y))
      (if a=b then 0 else dist s t * bits j) := by
  by_cases he : a=b
  · rw [ite_eq_left he,he,sub_self]
    exact residual_zero s t r _
  have hjn := J.width_le
  have hh := h.relative he hj (Recode.identity (by omega)) q (Y:=Y) hY
  simpa only [Function.id_comp,binary_add,Fintype.card_fin,ite_eq_right he] using hh.optimal s t

def Equidistant (r k : ℕ) (F : BitString d → BitString n → BitString j) :=
  ∀ a b : BitString d, ∀ (q : Mode) (m : ℕ) (Y : BitString n → BitString m),
    7*q.cost (coordinates Y)+6*(n+1) ≤ k →
    IsLeast (residual s t r (binary (F a) - binary (F b)) (binary Y))
      (if a=b then 0 else dist s t * bits j)

theorem SpaceOf.equidistant (h : SpaceOf J.embed (decoders j (2^(j-1)) k) k r T)
    (hj : 0<j) : Equidistant s t r k (J.write ∘ T) :=
  fun a b q _ Y hY => h.pair_price s t hj a b q Y hY

/-- The easy member is indexed by the zero parameter. At every pair
the relative network distance is maximal after all allowed edits,
while all the specified probe comparisons hold simultaneously. -/
theorem ambient_pairs (hJ : Bundle m x ε y δ J) (hj : 0<j) (hk : 6*(j+1)≤k)
    (h : Feasible J.embed k r d) :
    ∃ F : BitString d → BitString n → BitString j, Function.Injective F ∧
      F (origin d) = J.base ∧ (∀ a b, Comparison 3 x ε y δ (F a) (F b)) ∧
      Equidistant s t r k F := by
  obtain ⟨T,hT⟩ := h
  refine ⟨J.write ∘ T,J.injective.comp ?_,?_,fun _ _ => hJ.pairwise _ _,hT.equidistant s t hj⟩
  · have hp := Component.coord (j:=j) ⟨0,hj⟩
    exact hT.injective (Function.LeftInverse.injective J.section_id)
      (hp.mem hj le_rfl hk) hp (by omega)
  rw [Function.comp_apply,hT.linear.zero]
  funext z i
  simp [Encoder.write,Encoder.offset,blank,origin]

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
