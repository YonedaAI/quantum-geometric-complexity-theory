module

public import QGCT.Masking.QuerySignalBatch

/-!
# Additive shared encoding overhead for every output set
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

variable {β γ δ : ℝ}

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

variable {e : ℕ → ℝ}

variable {E₀ E₁ : Gauge}

open Noise (oneBit)

variable {V₀ : ℕ → ℝ}

open Cslib.Circuits

variable (J : Template n j)

open QGCT.Batch

variable {w : ℕ}

def Template.bus (u : Fin l → BooleanFunction j) (x : BitString n) : BitString (2+l) :=
  Fin.append ![J.base x,J.mask x] (fun i => u i (J.read x))

def outputGate (i : Fin l) (x : BitString (2+l)) :=
  front 2 l x 0 ^^ (front 2 l x 1 && back 2 l x i)

theorem outputGate_size (i : Fin l) : size (outputGate i) ≤ 5 :=
  ((Synthesis.of_mem (s:=inputs (2+l)) ⟨Fin.castAdd l 0,rfl⟩).xor
    ((Synthesis.of_mem (s:=inputs (2+l)) ⟨Fin.castAdd l 1,rfl⟩).and
      (Synthesis.of_mem (s:=inputs (2+l)) ⟨Fin.natAdd 2 i,rfl⟩))).complexity_le

theorem outputGates_size (l : ℕ) : poolCost (Set.range (@outputGate l)) ≤ 5*l := by
  apply (range_cost _).trans
  simpa [size,mul_comm] using sum_le_sum (s:=univ) (fun i _ => outputGate_size (l:=l) i)

theorem Template.bus_controls (u : Fin l → BooleanFunction j) :
    coordinates (J.bus u) ⊆ ({J.base} ∪ {J.mask}) ∪ (fun v => v ∘ J.read) '' (Set.range u) := by
  rintro _ ⟨i,rfl⟩
  cases i using Fin.addCases with
  | left i =>
    left
    fin_cases i
    · left;exact funext fun x => by simp [bus]
    right;exact funext fun x => by simp [bus]
  | right i => exact .inr ⟨u i,⟨i,rfl⟩,funext fun x => by simp [bus]⟩

theorem Template.inputs_cost (u : Fin l → BooleanFunction j) (w : ℕ) :
    batchCost (coordinates (J.bus u)) w ≤
      w*(size J.base+size J.mask) + (batchCost (Set.range u) w + w) := by
  apply (batch_mono (J.bus_controls u) _).trans
  apply (batch_union ..).trans
  apply Nat.add_le_add _ (J.read_wire.batch ..)
  apply (batchCost_upper ..).trans
  exact Nat.mul_le_mul_left _ ((union_cost ..).trans
    (by simp only [← batchCost_one,singleton_cost_one];exact le_rfl))

theorem Template.output_image (u : Fin l → BooleanFunction j) :
    (fun v => v ∘ J.bus u) '' Set.range (@outputGate l) = J.write '' Set.range u := by
  have hh (i : Fin l) : outputGate i ∘ J.bus u = J.write (u i) := by
    funext x
    simp [bus,write,outputGate]
  ext f
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨u i,⟨i,rfl⟩,(hh i).symm⟩
  rintro ⟨_,⟨i,rfl⟩,rfl⟩
  exact ⟨_,⟨i,rfl⟩,hh i⟩

theorem Template.batch_upper (S : Pool j) (w : ℕ) :
    batchCost (J.write '' S) w ≤ batchCost S w + w*(size J.base + size J.mask + 5*S.ncard + 1) := by
  let e : Fin S.ncard ≃ S := (Fintype.equivFinOfCardEq (by rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card])).symm
  let u := fun i => (e i).val
  have hu : Set.range u = S := by
    ext f
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    intro hf
    exact ⟨e.symm ⟨f,hf⟩,by simp [u]⟩
  have hh := batch_substitution (J.bus u) (Set.range (@outputGate S.ncard)) w
  rw [J.output_image,hu] at hh
  apply hh.trans
  have ht := J.inputs_cost u w
  rw [hu] at ht
  exact (Nat.add_le_add ht ((batchCost_upper ..).trans
    (Nat.mul_le_mul_left _ (outputGates_size _)))).trans_eq (by ring)

theorem Template.price_upper (S : Pool j) :
    maximumPrice (J.write '' S) ≤ maximumPrice S + (size J.base + size J.mask + 5*S.ncard + 1 : ℕ) :=
  batch_price_add _ (J.batch_upper S)

theorem Template.pool_upper (S : Pool j) :
    poolCost (J.write '' S) ≤ poolCost S + (size J.base + size J.mask + 5*S.ncard + 1) := by
  simpa only [batchCost_one,one_mul] using J.batch_upper S 1

end Coherent.Quotients.Fusion

end QGCT.Masking
