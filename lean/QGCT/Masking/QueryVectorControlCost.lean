module

public import QGCT.Masking.QueryVectorShared

/-!
# Cost and exact support growth of a shared switch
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

open Noise (weight)

def pulse (p : ℕ) (x : BitString (j+p)) (i : Fin j) :=
  hit (back j p x) && front j p x i

theorem hit_cost (p : ℕ) : size (@hit p) ≤ 2*p+1 :=
  (Boolean.synthesis_minterm id (origin p)).complexity_le

theorem pulse_cost (p : ℕ) (i : Fin j) : size (fun x => pulse p x i) ≤ 2*p+2 := by
  have hu : size (fun x => front j p x i) ≤ 0 :=
    (Synthesis.of_mem (s:=inputs (j+p)) ⟨Fin.castAdd p i,rfl⟩).complexity_le
  apply (Boolean.complexity_and_le (hit ∘ back j p) _).trans
  exact (Nat.add_le_add_right (Nat.add_le_add
    ((complexity_select (@hit p) (Fin.natAdd j)).trans (hit_cost p)) hu) _).trans (by omega)

variable (J : Encoder n j)

theorem Encoder.mask_cost (p : ℕ) :
    size (J.extend p).mask ≤ size J.mask + 2*p+2 := by
  apply (Boolean.complexity_and_le (J.mask ∘ front n (j+p)) (hit ∘ tag)).trans
  have hu : size (hit ∘ (@tag n j p)) ≤ 2*p+1 :=
    (complexity_select (@hit p) (fun i => Fin.natAdd n (Fin.natAdd j i))).trans (hit_cost p)
  exact (Nat.add_le_add_right (Nat.add_le_add (complexity_pad (j+p) J.mask) hu) _).trans (by unfold size;omega)

theorem Encoder.base_cost (p : ℕ) (i : Fin j) :
    size ((J.extend p).wire i).base ≤ size (J.wire i).base + 2*p+6 := by
  apply (split_size (J.wire i).base (fun x => pulse p x i)).trans
  exact (Nat.add_le_add_right (Nat.add_le_add_left (pulse_cost p i) _) _).trans (by omega)

theorem Encoder.local_extend (h : Local m J.base) (hp : j+p≤m) :
    Local m (J.extend p).base := h.split (local_all hp (pulse p))

theorem weight_sum (f : BooleanFunction n) :
    weight f = ∑ x, if f x then 1 else 0 := by
  rw [weight,Finset.sum_boole]
  simp

theorem Encoder.weight (p : ℕ) :
    Noise.weight (J.extend p).mask = 2^j * Noise.weight J.mask := by
  rw [weight_sum,weight_sum,sum_blocks,sum_blocks]
  simp only [extend,old,tag,front_append,back_append]
  rw [sum_eq_single (origin p)]
  · simp [hit,BitString]
  · intro u _ hu
    simp [hit,hu]
  simp

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
