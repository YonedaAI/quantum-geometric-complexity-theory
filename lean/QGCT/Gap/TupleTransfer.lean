module

public import QGCT.Gap.TupleTypical

/-!
# Transferring simultaneous savings to one scalar output

All cuts of the same table are controlled at once, even when
the address and data maps are chosen after seeing the table.
Every N uses exactly the same ordinary complexity estimate.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


variable {c : ℕ} {f : BooleanFunction m} {v : Table n d}

def Presents (v : Table n d) (f : BooleanFunction m) :=
  n+d = m ∧ ∃ (addr : Fin d → Fin m) (data : Fin n → Fin m), readout addr data v = f

theorem Presents.price (hv : Presents v f) :
    maximumPrice {f} ≤ maximumPrice (Set.range v) + fee d := by
  obtain ⟨_,a,b,rfl⟩ := hv
  exact readout_price (plain _) _ _ _

theorem Presents.batch (hv : Presents v f) (N : ℕ) :
    batchCost {f} N ≤ batchCost (Set.range v) N + N*fee d := by
  obtain ⟨_,a,b,rfl⟩ := hv
  exact readout_batch (plain _) _ _ _ _

theorem Presents.cost (hv : Presents v f) :
    gates f ≤ poolCost (Set.range v) + fee d := by
  obtain ⟨_,a,b,rfl⟩ := hv
  exact readout_cost (plain _) _ _ _

theorem Typical.near (h : Typical c f) (he : n+d = m) (hd : c*d ≤ n) (v : Table n d) :
    c^2 * poolCost (Set.range v) ≤ (c+1)^2 * gates f := by
  have hm : c*m ≤ (c+1)*max n d := by
    calc
      _ = c*n + c*d := by rw [← he,mul_add]
      _ ≤ c*n + n := Nat.add_le_add_left hd _
      _ = (c+1)*n := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  have hp : 0 < max n d := by have := h.pos; omega
  have hu := Nat.mul_le_mul_left c (h.dominates _ _ he v)
  have ht := Nat.mul_le_mul_left ((c+1)*gates f) hm
  apply Nat.le_of_mul_le_mul_left _ hp
  linarith only [hu,ht]

theorem Typical.decoder (h : Typical c f) (he : n+d = m) (hn : 4*c*m ≤ 2^n) :
    c*fee d ≤ gates f := by
  have hm := h.pos
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    _ ≤ m*(c*(4*2^d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((fee_le d).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))
    _ = 4*c*m*2^d := by ring
    _ ≤ 2^n*2^d := Nat.mul_le_mul_right _ hn
    _ = 2^m := by rw [← pow_add,he]
    _ ≤ _ := h.hard.le

theorem Typical.cost (h : Typical c f) (hv : Presents v f)
    (hd : c*d ≤ n) (hn : 4*c*m ≤ 2^n) :
    (c-1)*gates f ≤ c*poolCost (Set.range v) ∧
    c^2*poolCost (Set.range v) ≤ (c+1)^2*gates f := by
  refine ⟨?_,h.near hv.1 hd v⟩
  have hh := Nat.mul_le_mul_left c hv.cost
  rw [mul_add] at hh
  rw [Nat.sub_mul,one_mul]
  have := h.decoder hv.1 hn
  omega

theorem Typical.batch (h : Typical c f) (hv : Presents v f)
    (hd : c*d ≤ n) (hn : 4*c*m ≤ 2^n) (N : ℕ) :
    c^2*(N*poolCost (Set.range v) - batchCost (Set.range v) N) ≤
      c^2*(N*gates f - batchCost {f} N) + (3*c+1)*N*gates f := by
  have hu := Nat.mul_le_mul_left N (h.near hv.1 hd v)
  have ht := Nat.mul_le_mul_left (c*N) (h.decoder hv.1 hn)
  have hh := Nat.mul_le_mul_left (c^2) (hv.batch N)
  have hx : c^2*(N*poolCost (Set.range v)) + c^2*batchCost {f} N ≤
      c^2*(N*gates f) + c^2*batchCost (Set.range v) N + (3*c+1)*N*gates f := by
    linarith only [hu,ht,hh]
  rw [Nat.mul_sub,Nat.mul_sub]
  omega

theorem Typical.gap (h : Typical c f) (hv : Presents v f)
    (hd : c*d ≤ n) (hn : 4*c*m ≤ 2^n) :
    (c:ℝ)^2*(poolCost (Set.range v) - maximumPrice (Set.range v)) ≤
      (c:ℝ)^2*(gates f - maximumPrice {f}) + (3*c+1:ℝ)*gates f := by
  have hu : (c:ℝ)^2*poolCost (Set.range v) ≤ (c+1:ℝ)^2*gates f := by
    exact_mod_cast h.near hv.1 hd v
  have ht : (c:ℝ)*fee d ≤ gates f := by exact_mod_cast h.decoder hv.1 hn
  have hh := mul_le_mul_of_nonneg_left hv.price (sq_nonneg (c:ℝ))
  linarith only [hu,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg c),hh]

end QGCT.Gap.Tuple
