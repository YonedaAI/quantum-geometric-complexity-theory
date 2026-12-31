module

public import QGCT.Masking.QueryVectorControlCost

/-!
# Quadratic shared programs for the vector reference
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

open Cslib.Circuits.Boolean (interpretation)

theorem coords_comp (F : BitString n → BitString j) (φ : BitString m → BitString n) :
    (fun f => f ∘ φ) '' coordinates F = coordinates (F ∘ φ) := by
  rw [coordinates,coordinates,← Set.range_comp]
  rfl

theorem project_cost (F : BitString n → BitString j) {φ : BitString m → BitString n}
    (h : Wiring φ) : poolCost (coordinates (F ∘ φ)) ≤ poolCost (coordinates F) + 1 := by
  simpa only [batchCost_one,coords_comp] using h.batch (coordinates F) 1

theorem finished {S T : Pool n} (h : Synthesis interpretation S T k) :
    poolCost T ≤ poolCost S + k :=
  ((optimalPrice n).mono Set.subset_union_left).trans (synthesis_cost h)

theorem shared_xor (F G : BitString n → BitString j) :
    poolCost (coordinates (fun x i => F x i ^^ G x i)) ≤
      poolCost (coordinates F) + poolCost (coordinates G) + 4*j := by
  let S := coordinates F ∪ coordinates G
  have hh (i : Fin j) : Synthesis interpretation S {fun x => F x i ^^ G x i} 4 :=
    (Synthesis.of_mem (s:=S) (Set.mem_union_left _ ⟨i,rfl⟩)).xor
      (Synthesis.of_mem (s:=S) (Set.mem_union_right _ ⟨i,rfl⟩))
  have ht := Synthesis.family (fun i x => F x i ^^ G x i) (fun _ => 4) hh
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] at ht
  exact (finished ht).trans (Nat.add_le_add_right (union_cost ..) _)

theorem shared_seed {K : Type*} [Field K] [Algebra (ZMod 2) K] {B : BinaryBasis j K}
    (hb : IsPower B) :
    poolCost (coordinates (seed B (k+1)).base) ≤ k*(productCost j+4*j) := by
  let y (x : BitString ((k+1)*j+j)) := encode B (argumentWord (k+1) j x)
  let z (i : Fin (k+1)) (x : BitString ((k+1)*j+j)) := QGCT.Masking.coefficients B (k+1) x i
  have hy : wires B y ⊆ inputs ((k+1)*j+j) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.natAdd ((k+1)*j) i,funext fun x => (coord_encode B i (argumentWord (k+1) j x)).symm⟩
  have hz (l : Fin (k+1)) : wires B (z l) ⊆ inputs ((k+1)*j+j) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.castAdd j (finProdFinEquiv (l,i)),
      funext fun x => (coord_encode B i (coefficientWords (k+1) j x l)).symm⟩
  have hh := finished (synthesis_power_evaluate B hb y hy z hz)
  rw [show poolCost (inputs ((k+1)*j+j))=0 from (optimalPrice _).free,zero_add] at hh
  exact hh

theorem shared_pulse (p j : ℕ) : poolCost (coordinates (@pulse j p)) ≤ j*(2*p+2) := by
  apply (range_cost _).trans
  simpa [size] using sum_le_sum (s:=univ) (fun i _ => pulse_cost (j:=j) p i)

theorem Encoder.reference (J : Encoder n j) (p : ℕ) :
    poolCost (coordinates (J.extend p).base) ≤
      poolCost (coordinates J.base) + j*(2*p+6) + 2 := by
  have hf : Wiring (front n (j+p)) := fun i => .inr ⟨Fin.castAdd (j+p) i,fun _ => rfl⟩
  have hg : Wiring (back n (j+p)) := fun i => .inr ⟨Fin.natAdd n i,fun _ => rfl⟩
  apply (shared_xor (J.base ∘ front n (j+p)) (pulse p ∘ back n (j+p))).trans
  exact (Nat.add_le_add_right (Nat.add_le_add (project_cost _ hf)
    ((project_cost _ hg).trans (Nat.add_le_add_right (shared_pulse ..) _))) _).trans_eq (by ring)

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
