module

public import QGCT.TraceRank.Lists

/-!
# Two lists give an explicit family with few valid witnesses
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.TraceRank

variable {X Y : Type*} {f g : X → Y → ℂ} {k l : ℕ}
open Langlands.Arithmetic Alignment Pairing

open Cslib
variable {m : ℕ}

/-- Each row of an m by m bit array gives one point of a graph. -/
abbrev Point (m : ℕ) := Lex (Fin m × Lex (BitString m))
abbrev Label (m : ℕ) := WithBot (Point m)

instance labelFintype (m : ℕ) : Fintype (Label m) :=
  inferInstanceAs (Fintype (Option (Point m)))

local instance (priority := high) labelDec (m : ℕ) : DecidableEq (Label m) :=
  (inferInstance : LinearOrder (Label m)).toDecidableEq

theorem rows_size (m : ℕ) : (rows (⊥ : Label m)).card = m * 2^m := by
  have e : Fintype.card (Label m) = m * 2^m + 1 := by
    change Fintype.card (Option (Point m)) = _
    rw [Fintype.card_option]
    simp [Point,BitString]
  rw [rows,card_erase_of_mem (mem_univ _),card_univ,e]
  omega

def block (x : BitString (m*m)) (i : Fin m) : BitString m :=
  fun j => x (finProdFinEquiv (i,j))

def point (i : Fin m) (z : BitString m) : Label m :=
  ↑(toLex (i,toLex z) : Point m)

def graph (x : BitString (m*m)) : Finset (Label m) :=
  univ.image (fun i => point i (block x i))

theorem contains (x : BitString (m*m)) (i : Fin m) (z : BitString m) :
    point i z ∈ graph x ↔ block x i = z := by
  simp [graph,point,Prod.ext_iff]

theorem graph_inj : Function.Injective (graph (m := m)) := by
  intro x y he
  funext t
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective t
  have hx : point i (block y i) ∈ graph x := by rw [he,contains]
  exact congrFun ((contains _ _ _).mp hx) j

open scoped symmDiff
def tableOf (x y : BitString (m*m)) : Label m → Bool := subsetBits (graph x ∆ graph y)

theorem test_point (x y : BitString (m*m)) (i : Fin m) (z : BitString m) :
    tableOf x y (point i z) = (decide (block x i = z) ^^ decide (block y i = z)) := by
  by_cases h : block x i = z <;> by_cases h' : block y i = z <;>
    simp [tableOf,subsetBits,mem_symmDiff,contains,h,h']

theorem empty_root (x y : BitString (m*m)) : tableOf x y ⊥ = false := by
  simp [tableOf,subsetBits,mem_symmDiff,graph,point]

theorem accepted (x y : BitString (m*m)) :
    (∃ i, tableOf x y i = true) ↔ x ≠ y := by
  simp only [tableOf,subsetBits,Equiv.coe_fn_mk,decide_eq_true_eq]
  change (graph x ∆ graph y).Nonempty ↔ _
  rw [← ne_empty_iff_nonempty, Ne, symmDiff_eq_empty,graph_inj.eq_iff]

theorem few (x y : BitString (m*m)) : Phase.count (tableOf x y) ≤ 2*m := by
  have he : Quantum.accepting (tableOf x y) = graph x ∆ graph y := by
    ext i
    simp [Quantum.accepting,tableOf,subsetBits]
  have hu : graph x ∆ graph y ⊆ graph x ∪ graph y := fun _ hi =>
    mem_union.mpr ((mem_symmDiff.mp hi).imp And.left And.left)
  rw [Phase.count,he,two_mul]
  refine (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) <;>
    exact card_image_le.trans (by simp)
end QGCT.TraceRank
