module

public import QGCT.Jets.LogAxis

/-!
# Interleaving all shifts of finitely many positive rates

A variable has an ordinary natural number index. Its residue
specifies the sampling rate, and its quotient gives the offset.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter QGCT.Jets
open scoped Topology Classical

namespace QGCT.Rates


variable {D : ℕ}

def index (a : Fin (D+1)) (k : ℕ) := a.val + (D+1)*k
def rate (D i : ℕ) : Fin (D+1) := ⟨i % (D+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
def offset (D i : ℕ) := i / (D+1)

@[simp] theorem rate_index (a : Fin (D+1)) (k : ℕ) : rate D (index a k) = a := by
  apply Fin.ext
  simp [rate,index,Nat.mod_eq_of_lt a.isLt]

@[simp] theorem offset_index (a : Fin (D+1)) (k : ℕ) : offset D (index a k) = k := by
  simp [offset,index,Nat.add_mul_div_left _ _ (Nat.succ_pos _),Nat.div_eq_of_lt a.isLt]

@[simp] theorem unpack (D i : ℕ) : index (rate D i) (offset D i) = i :=
  Nat.mod_add_div _ _

def code (D : ℕ) : Fin (D+1) × ℕ ≃ ℕ where
  toFun x := index x.1 x.2
  invFun i := (rate D i,offset D i)
  left_inv := by rintro ⟨a,k⟩; simp
  right_inv := unpack D

theorem index_limit (a : Fin (D+1)) : Tendsto (index a) atTop atTop := by
  refine tendsto_atTop_mono (f := id) ?_ tendsto_id
  exact fun k => (Nat.le_mul_of_pos_left k (Nat.succ_pos D)).trans (Nat.le_add_left _ _)

theorem offset_limit (D : ℕ) : Tendsto (offset D) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (k*(D+1))] with i hi
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 hi

def block (D : ℕ) (u : ℕ → ℝ) (n i : ℕ) :=
  u (((rate D i).val+1)*n+offset D i)

@[simp] theorem block_index (u : ℕ → ℝ) (n : ℕ) (a : Fin (D+1)) (k : ℕ) :
    block D u n (index a k) = u ((a.val+1)*n+k) := by simp [block]

end QGCT.Rates
