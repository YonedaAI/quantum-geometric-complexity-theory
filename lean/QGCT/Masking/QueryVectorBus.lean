module

public import QGCT.Masking.QueryVectorSparse

/-!
# The additive program overhead is shared by the entire output vector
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

variable (J : Encoder n j)

def Encoder.bus (U : Payload j) (x : BitString n) :=
  glue (J.base x) (fun _ : Fin 1 => J.mask x) (U (J.read x))

def mux (j : ℕ) (x : BitString (j+(1+j))) (t : Fin j) := old x t ^^ (aux x 0 && tag x t)

theorem mux_cost (j : ℕ) : poolCost (coordinates (mux j)) ≤ 5*j := by
  have hh (i : Fin j) : size (fun x => mux j x i) ≤ 5 :=
    ((Synthesis.of_mem (s:=inputs (j+(1+j))) ⟨Fin.castAdd (1+j) i,rfl⟩).xor
      ((Synthesis.of_mem (s:=inputs (j+(1+j))) ⟨Fin.natAdd j (Fin.castAdd j (0:Fin 1)),rfl⟩).and
        (Synthesis.of_mem (s:=inputs (j+(1+j))) ⟨Fin.natAdd j (Fin.natAdd 1 i),rfl⟩))).complexity_le
  apply (range_cost _).trans
  simpa [size,mul_comm] using sum_le_sum (s:=univ) (fun i _ => hh i)

theorem Encoder.outputs (U : Payload j) : mux j ∘ J.bus U = J.write U := by
  funext x i
  simp [mux,bus,write,offset]

theorem Encoder.inputs (U : Payload j) :
    coordinates (J.bus U) ⊆ coordinates J.base ∪ {J.mask} ∪ coordinates (U ∘ J.read) := by
  rintro _ ⟨i,rfl⟩
  cases i using Fin.addCases with
  | left i => exact Or.inl (Or.inl ⟨i,by funext;simp [bus,glue]⟩)
  | right i =>
    cases i using Fin.addCases with
    | left i => exact Or.inl (Or.inr (by funext;simp [bus,glue]))
    | right i => exact Or.inr ⟨i,by funext;simp [bus,glue]⟩

def Encoder.overhead := poolCost (coordinates J.base) + size J.mask + 5*j + 1

theorem Encoder.batch_upper (U : Payload j) (w : ℕ) :
    batchCost (coordinates (J.write U)) w ≤
      batchCost (coordinates U) w + w*J.overhead := by
  have ho := batch_substitution (J.bus U) (coordinates (mux j)) w
  rw [coords_comp,J.outputs] at ho
  have hi := J.read_wire.batch (coordinates U) w
  rw [coords_comp] at hi
  have hbase : poolCost (coordinates J.base ∪ {J.mask}) ≤
      poolCost (coordinates J.base)+size J.mask := by
    apply (union_cost ..).trans
    exact Nat.add_le_add_left (show poolCost {J.mask} ≤ size J.mask from
      (show poolCost {J.mask} = size J.mask from optimalPrice_singleton _).le) _
  have hc := (batch_mono (J.inputs U) w).trans ((batch_union ..).trans
    (Nat.add_le_add ((batchCost_upper ..).trans (Nat.mul_le_mul_left w hbase)) hi))
  exact ho.trans ((Nat.add_le_add hc ((batchCost_upper ..).trans
    (Nat.mul_le_mul_left _ (mux_cost j)))).trans_eq (by unfold overhead;ring))

theorem Encoder.batch_lower (U : Payload j) (w : ℕ) :
    batchCost (coordinates U) w ≤ batchCost (coordinates (J.write U)) w + w := by
  have hh := J.embed_wire.batch (coordinates (J.write U)) w
  rwa [coords_comp,J.recover] at hh

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
