module

public import QGCT.Masking.QueryEntropyProjection
public import QGCT.Masking.QueryInterpolationReduction
public import QGCT.Masking.PositionCircuit

/-!
# Cost of recording an isolated address in a projected bucket

A shared projection feeds one bit for the presence of an isolated
entry and one bit for each remaining address coordinate.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits Cslib.Circuits.Boolean QGCT.Moments QGCT.Voting
open scoped Classical

namespace Coherent.Entropy

open Interpolation Amplifier

variable {k m n t A : ℕ}

theorem cost_coordinates (F : BitString n → BitString m) :
    poolCost (coordinates F) = complexity interpretation F := by
  obtain ⟨C,hC,hc⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := F)
  apply le_antisymm
  · rw [← hc]
    apply poolCost_le C.program
    rintro _ ⟨i,rfl⟩
    exact mem_available.mpr ⟨C.outputs i,fun x => congrFun (hC x) i⟩
  obtain ⟨p,hp⟩ := poolCost_spec (coordinates F)
  have hw (i : Fin m) : ∃ w, ∀ x, p.trace interpretation x w = F x i :=
    mem_available.mp (hp (show (fun x => F x i) ∈ coordinates F from ⟨i,rfl⟩))
  choose w hw using hw
  exact complexity_le_of_computes ⟨p,w⟩ (fun x => funext fun i => hw i x)

theorem chain (F : BitString n → BitString m) (G : BitString m → BitString t) :
    poolCost (coordinates (G ∘ F)) ≤ poolCost (coordinates F) + poolCost (coordinates G) := by
  rw [cost_coordinates,cost_coordinates,cost_coordinates]
  exact complexity_comp_le F G

theorem tail_free (k m : ℕ) : poolCost (coordinates (back k m)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply poolCost_le (Program.empty)
  rintro _ ⟨i,rfl⟩
  exact inputs_subset_available _ ⟨Fin.natAdd k i,rfl⟩

theorem index_cost (W : Fin k → BitString m) :
    poolCost (coordinates (index W)) ≤ k*(6*(m+1)+4) := by
  have hs (i : Fin k) : size (fun x => index W x i) ≤ 6*(m+1)+4 := by
    apply (complexity_xor_le (fun x => front k m x i)
      (character (W i) ∘ back k m)).trans
    have hi : size (fun x => front k m x i) ≤ 0 :=
      (Synthesis.of_mem (s := inputs (k+m)) ⟨Fin.castAdd m i,rfl⟩).complexity_le
    have ht := project_size (back k m) (character (W i))
    rw [tail_free,zero_add] at ht
    exact Nat.add_le_add_right ((Nat.add_le_add hi (ht.trans
      (character_small le_rfl _))).trans_eq (zero_add _)) _
  apply (range_cost _).trans
  simpa [size] using sum_le_sum (s := univ) (fun i _ => hs i)

def read (W : Fin k → BitString m) (b : BooleanFunction k) (r : BitString k → BitString m) :
    BooleanFunction (k+m) := fun x => b (index W x) && decide (r (index W x) = back k m x)

theorem read_cost (W : Fin k → BitString m) (b : BooleanFunction k)
    (r : BitString k → BitString m) :
    size (read W b r) ≤ 2*(k*(6*(m+1)+4)) + size b + poolCost (coordinates r) + (m*6+2) := by
  let u := r ∘ index W
  have hh : Synthesis interpretation (inputs (k+m))
      {fun x => decide (u x = back k m x)} (poolCost (coordinates u)+(m*6+1)) := by
    apply (pool_synthesis _ _).trans
    exact Positions.synthesis_eq_word u (back k m)
      (fun i => Or.inr ⟨i,rfl⟩) (fun i => Or.inl ⟨Fin.natAdd k i,rfl⟩)
  have hb : Synthesis interpretation (inputs (k+m)) {b ∘ index W} (size (b ∘ index W)) := by
    rw [size,← optimalPrice_singleton]
    exact pool_synthesis _ _
  apply (hb.and hh).complexity_le.trans
  have hu : poolCost (coordinates u) ≤ _ := chain (index W) r
  linarith only [hu,project_size (index W) b,index_cost W]

theorem read_estimate (hA : Dense A) (W : Fin k → BitString m) (b : BooleanFunction k)
    (r : BitString k → BitString m) :
    k*size (read W b r) ≤ (m+1)*A*2^k + k*(2*(k*(6*(m+1)+4))+(m*6+2)) := by
  have hr : k * poolCost (coordinates r) ≤ m * (A*2^k) := by
    apply (Nat.mul_le_mul_left _ (range_cost _)).trans
    rw [mul_sum]
    apply le_trans _ (show ∑ _ : Fin m, A*2^k ≤ m*(A*2^k) by simp)
    exact sum_le_sum fun i _ => hA k (fun x => r x i)
  linarith only [hA k b,hr,Nat.mul_le_mul_left k (read_cost W b r)]

end Coherent.Entropy

end QGCT.Masking
