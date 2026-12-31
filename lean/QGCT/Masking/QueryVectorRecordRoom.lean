module

public import QGCT.Masking.QueryVectorRecordCount

/-!
# A polynomial multiple of the gate budget covers all additional line tests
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
open QGCT.Langlands.Arithmetic

namespace Fiber

variable {I : Type*} {N : ℕ}

local notation "R" => (I → BitString n)

variable {r : ℕ} {E : Encoder n j} {U V : Payload j} {π σ : BooleanFunction j}
set_option synthInstance.maxSize 2048

def reserve (n k : ℕ) := 8*(n+2)*(n+k+2)

theorem reference_room (hj : j≤n) : referenceCost n j k + 1 ≤ conflictCost n j k := by
  have hc := count_mono (show j≤j+j by omega) (show k≤k+4*j by omega)
  have ht := count_mono hj (show k≤k from le_rfl)
  have hr : (n+k)*n ≤ Cube.cost (j+(j+(n+k))) := by
    apply le_trans (b:=(j+(j+(n+k)))*(j+(j+(n+k))))
    · exact Nat.mul_le_mul (by omega) (by omega)
    unfold Cube.cost
    omega
  unfold referenceCost conflictCost frameCost challengeCost
  omega

theorem record_room {t : ℕ} (hc : reserve n k ≤ t) :
    recordCost n (n+k+2) k (n+k) ≤ charges n t + Cube.cost (j+(j+(n+t))) := by
  let w := n+k+2
  let a := j+(j+(n+t))
  have hw : 16*w ≤ t := by
    apply le_trans _ hc
    exact Nat.mul_le_mul_right w (by omega)
  have hu : (w+k)*n ≤ t := by
    apply le_trans _ hc
    rw [reserve,mul_comm (8*(n+2))]
    change _ ≤ w*(8*(n+2))
    nlinarith only [Nat.zero_le (w*n),Nat.mul_le_mul_right n (show k ≤ w from by unfold w;omega)]
  have ht : t≤a := by unfold a;omega
  have hk : k≤w := by unfold w;omega
  have hd : n+k≤w := by unfold w;omega
  have hp : charges w k ≤ charges n t := count_mono (by omega : w+(w+k)≤n+(n+t))
    (by omega : k+(2*(w+k)+1)≤t+(2*(n+t)+1))
  apply Nat.add_le_add hp
  have hv := Nat.mul_le_mul (hu.trans ht) (show n+k≤a by omega)
  have hw' : 2≤w := by unfold w;omega
  have hl : 2*a ≤ a*a := Nat.mul_le_mul_right a (by omega)
  change (w+k)*n + (w+k)*2 + ((w+k)*n*(n+k) + (n+k+1)) ≤ a*a+a+(a*a+1)
  omega

theorem line_room {t : ℕ} (hj : j≤n) (hr : reserve n k ≤ t) :
    lineCost n j k + 1 ≤ conflictCost n j t := by
  have hk : k≤t := le_trans (show k≤reserve n k from by
    unfold reserve
    exact (show k≤n+k+2 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))) hr
  have he := count_mono (show j≤j+j by omega) (show k≤t+4*j by omega)
  have hf := count_mono hj hk
  have hg := record_room (j:=j) hr
  unfold conflictCost lineCost frameCost challengeCost
  omega

abbrev AllTests (n j k t : ℕ) := References n j t ⊕ LineTests n j k

def allTest (E : Encoder n j) (V : Payload j) :
    AllTests n j k d → BitString j → BitString j → Prop :=
  Sum.elim (reference E V) (lineTest E V)

theorem all_half (E : Encoder n j) (V : Payload j) (B : AllTests n j k d) :
    Half (allTest E V B) := by
  cases B with
  | inl b => exact reference_half E V b
  | inr b => exact line_half E V b

theorem all_count (hj : j≤n) (hr : reserve n k ≤ d) :
    Fintype.card (AllTests n j k d) ≤ 2^conflictCost n j d := by
  unfold AllTests
  rw [Fintype.card_sum]
  apply (Nat.add_le_add (reference_count ..) (line_count ..)).trans
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0<2)
  rw [add_mul,← pow_succ,← pow_succ]
  rw [mul_two (2^conflictCost n j d)]
  exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (reference_room hj))
    (Nat.pow_le_pow_right (by decide) (line_room hj hr))

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
