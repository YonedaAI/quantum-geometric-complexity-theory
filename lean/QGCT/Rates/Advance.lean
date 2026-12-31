module

public import QGCT.Jets.Indexed
public import QGCT.Rates.Density

/-!
# Advancing the different clocks preserves periodic assignments
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter QGCT.Jets
open scoped Topology Classical

namespace QGCT.Rates


open Jets.Index

variable (D : ℕ)

def jump (b i : ℕ) :=
  index (rate D i) (((rate D i).val+1)*b+offset D i)

theorem injective (b : ℕ) : Function.Injective (jump D b) := by
  intro i j he
  have ha := congrArg (rate D) he
  simp only [jump,rate_index] at ha
  have hk := congrArg (offset D) he
  simp only [jump,offset_index,ha,add_right_inj] at hk
  simpa only [unpack] using congrArg₂ index ha hk

theorem periodic {v : ℕ → ℝ} {b : ℕ} (hv : shifts v b = v) (k i : ℕ) :
    v (k*b+i) = v i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,add_comm (k*b),add_assoc]
    exact (congrFun hv (k*b+i)).trans ih

def advance : Action where
  jump := jump D
  inj := injective D
  periodic := by
    intro v b hv
    funext i
    have he : jump D b i = ((D+1)*((rate D i).val+1))*b+i := by
      calc
        _ = ((D+1)*((rate D i).val+1))*b+index (rate D i) (offset D i) := by
          unfold jump index
          ring
        _ = _ := by rw [unpack]
    change v (jump D b i) = v i
    rw [he,periodic hv]

theorem follows (u : ℕ → ℝ) : Follows (advance D) (block D u) := by
  intro n b
  funext i
  change block D u n (jump D b i) = _
  simp [jump,block,mul_add,add_assoc]

theorem mixed_free {p g : ℕ → ℝ} (h : Law p g) (u : Primitive (fun k => g (k+1)))
    (hp : ∀ k, 0 < p k) (h0 : g 0 = 0) (q : Rule)
    (hz : Relation q (block D (moments p g))) : q = 0 := by
  by_contra hn
  obtain ⟨r,hr,he⟩ := remove_time (advance D) (follows D _) q hn hz
  exact hr (after_zero D h u hp h0 r he)

end QGCT.Rates
