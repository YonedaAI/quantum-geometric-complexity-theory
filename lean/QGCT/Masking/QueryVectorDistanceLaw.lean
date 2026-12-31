module

public import QGCT.Masking.QueryVectorDistance

/-!
# All low-price permutations preserve the robust relative rank obstruction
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

/-- A cheap injective recoding of the output alphabet is allowed to be nonlinear. -/
def Recode (k : ℕ) (H : BitString j → BitString j) :=
  Function.Injective H ∧ Mode.prices.cost (coordinates H) + 6*(j+1) ≤ k

theorem Recode.identity (h : 6*(j+1) ≤ k) : Recode (j:=j) k id := by
  have ht : coordinates (id : BitString j → BitString j) = inputs j := rfl
  have hf : Mode.prices.cost (inputs j) ≤ 0 := by
    apply Nat.ceil_le.mpr
    apply le_trans (maximum_cost _)
    simpa using (show (poolCost (inputs (U:=Bool) j) : ℝ) ≤ 0 by
      rw [show poolCost (inputs (U:=Bool) j) = 0 from (optimalPrice j).free]
      simp)
  exact ⟨Function.injective_id,by rw [ht];omega⟩

theorem Recode.admits {H : BitString j → BitString j} (h : Recode k H) (hj : 0<j)
    (hp : Component π) : π ∘ H ∈ decoders j (2^(j-1)) k := by
  refine ⟨fun b => le_trans ?_ (hp.balanced hj b),?_⟩
  · apply card_le_card_of_injOn H _ h.1.injOn
    exact fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  apply (maximum_singleton H π).trans
  apply le_trans _ (Nat.cast_le (α:=ℝ) |>.mpr h.2)
  rw [Nat.cast_add]
  exact add_le_add (Mode.prices.price_le _) ((maximum_complexity _).trans (Nat.cast_le.mpr hp.size))

theorem Protected.relative {H : BitString j → BitString j} {Y : BitString n → BitString m}
    (h : Protected φ (decoders j (2^(j-1)) k) k r U) (hf : F ∘ φ = U)
    (hj : 0<j) (hH : Recode k H) (q : Mode)
    (hY : q.cost (coordinates Y) + 6*((binary Y).rank+1) ≤ k) :
    DistanceMod r (binary (H ∘ F)) (binary Y) :=
  distance_of_hard q (fun π hp => h.compose (F:=F) (π:=π ∘ H) hf (hH.admits hj hp)) hY

theorem SpaceOf.relative {H : BitString j → BitString j} {Y : BitString n → BitString m}
    (h : SpaceOf J.embed (decoders j (2^(j-1)) k) k r T)
    {a b : BitString d} (he : a≠b) (hj : 0<j) (hH : Recode k H) (q : Mode)
    (hY : 7*q.cost (coordinates Y)+6*(n+1) ≤ k) :
    DistanceMod r (binary (H ∘ add (J.write (T a)) (J.write (T b)))) (binary Y) :=
  distance_of_pool q (fun _ hp => (h.diff he).pair (hH.admits hj hp)) hY

theorem SpaceOf.one {H : BitString j → BitString j} {Y : BitString n → BitString m}
    (h : SpaceOf J.embed (decoders j (2^(j-1)) k) k r T)
    {a : BitString d} (he : a≠origin d) (hj : 0<j) (hH : Recode k H) (q : Mode)
    (hY : 7*q.cost (coordinates Y)+6*(n+1) ≤ k) :
    DistanceMod r (binary (H ∘ J.write (T a))) (binary Y) :=
  distance_of_pool q (fun _ hp => (h.safe a he).write (hH.admits hj hp)) hY

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
