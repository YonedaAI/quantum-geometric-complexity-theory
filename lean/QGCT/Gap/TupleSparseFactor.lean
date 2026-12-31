module

public import QGCT.Gap.TupleSparseTransfer

/-!
# A multiplicative comparison for sparse paid columns

No distributional assumption is made on the truth tables.
The factors are uniform over all exchange multiplicities and
independent of k except through its logarithm.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Sparse

variable {v : Fin k → BooleanFunction n} {q R t : ℕ}
  {i j : Fin k} {x : BitString n}


open Balance (paid mem_paid)
open Slices.Lift (countPrice)

variable {f : BooleanFunction m} {z : ℕ}

def Distinct (v : Fin k → BooleanFunction n) :=
  Function.Injective v ∧ ∀ i, v i ∉ inputs n

theorem Distinct.lower (h : Distinct v) (N : ℕ) : N*k ≤ batchCost (Set.range v) N := by
  have he : paid (Set.range v) = (Set.range v).toFinset := by
    ext f
    rw [mem_paid,Set.mem_toFinset]
    refine ⟨fun h => h.1,?_⟩
    rintro ⟨i,rfl⟩
    exact ⟨⟨i,rfl⟩,h.2 i⟩
  have hh : (paid (Set.range v)).card = k := by
    rw [he,← Set.ncard_eq_toFinset_card',Set.ncard_range_of_injective h.1,
      Nat.card_eq_fintype_card,Fintype.card_fin]
  simpa [countPrice,hh] using price_le_batch (countPrice n) Nat.one_pos (Set.range v) N

theorem Code.transfer (h : Code v f t) (hv : Distinct v) (ht : 0 < t) (hk : t ≤ k) :
    Transfer (Set.range v) {f} (13*rounds n k+2) (queries n k t) (rounds n k+1) := by
  let R := rounds n k
  have hr : 0 < R := positive _ _
  constructor
  · intro N
    have hu : rounds n k*k+1+6*queries n k t ≤ (13*rounds n k+1)*k := by
      unfold queries
      have hh : 1 ≤ k := ht.trans_le hk
      have h₁ := Nat.mul_le_mul_right (rounds n k) hk
      linarith only [hh,h₁]
    have h₁ := (Nat.mul_le_mul_left N hu).trans_eq (show N*((13*rounds n k+1)*k) =
      (13*rounds n k+1)*(N*k) by ring)
    have h₂ := h₁.trans (Nat.mul_le_mul_left _ (hv.lower N))
    exact ((h.forward N).trans (Nat.add_le_add_left h₂ _)).trans_eq (by ring)
  intro N
  have hu : k*(R-1)+2 ≤ (R+1)*k := by
    have h₁ : k*(R-1)+k = k*R := by rw [← Nat.mul_succ,show (R-1).succ = R by omega]
    linarith only [h₁,ht,hk]
  have h₁ := (Nat.mul_le_mul_left N hu).trans_eq (show N*((R+1)*k) =
    (R+1)*(N*k) by ring)
  have h₂ := h₁.trans (Nat.mul_le_mul_left _ (hv.lower N))
  apply (Nat.mul_le_mul_left N h.reverse.cost).trans
  rw [Nat.mul_add,Nat.mul_left_comm N (queries n k t)]
  exact Nat.add_le_add_left h₂ _

theorem constant (ht : 0 < t) (hr : 0 < R) :
    (13*R+2)*(2*t*R)+(R+1) ≤ 32*t*R^2 := by
  have h₁ : R ≤ t*R := Nat.le_mul_of_pos_left R ht
  have h₂ : t*R ≤ t*R^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hr)
  linarith only [hr,h₁,h₂]

theorem Code.pull (h : Code v f t) (hv : Distinct v) (ht : 0 < t) (hk : t ≤ k)
    (hz : 1 ≤ z) (hf : HasFactor {f} z) :
    HasFactor (Set.range v) (32*t*(rounds n k)^2*z) := by
  apply ((h.transfer hv ht hk).factor hf).mono
  have hh := Nat.mul_le_mul_right z (constant ht (positive n k))
  unfold queries
  exact le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hz) _)
    (by rwa [← Nat.add_mul])

end Sparse

end QGCT.Gap.Tuple