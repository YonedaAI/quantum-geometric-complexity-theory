module

public import QGCT.Gap.DenError

/-!
# A quantitative bound on the error at one stage

The capacity inequalities hold for every packing, even if
its total is suboptimal. The missing weight at the eight
edges pays for the deviation from a perfect halving.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {k b : ℕ}

variable {u : Edge k → Color → ℕ}

structure Loose (b : ℕ) (u : Edge k → Color → ℕ) : Prop where
  supported : (graph k).Supported u
  bound : ∀ e, Graph.row u e ≤ b
  capacity : ∀ v c, (graph k).port u v c ≤ b

def loss (b : ℕ) (u : Edge k → Color → ℕ) (i : Fin k) (j : Fin 8) :=
  b - Graph.row u (i,j)

def before (b : ℕ) (u : Edge k → Color → ℕ) (r : Fin (k+1)) : ℕ :=
  if h : 0 < r.val then loss b u ⟨r.val-1,by omega⟩ 6 else 0

@[simp] theorem before_zero (b : ℕ) (u : Edge k → Color → ℕ) : before b u 0 = 0 :=
  by simp [before]

@[simp] theorem before_succ (b : ℕ) (u : Edge k → Color → ℕ) (i : Fin k) :
    before b u i.succ = loss b u i 6 := by simp [before]

namespace Loose

variable (h : Loose b u)
include h

theorem edge (i : Fin k) (j : Fin 8) :
    u (i,j) 0 + u (i,j) 1 + u (i,j) 2 + loss b u i j = b := by
  rw [← row_sum,loss,Nat.add_sub_of_le (h.bound _)]

theorem first_red (i : Fin k) : u (i,1) 0 ≤ u (i,2) 0 +
    loss b u i 2 + loss b u i 3 + loss b u i 4 ∧
    u (i,2) 0 ≤ u (i,1) 0 + loss b u i 1 + loss b u i 3 := by
  have c₀ := h.capacity (node i 2) 0
  have c₁ := h.capacity (node i 2) 1
  have d₀ := h.capacity (node i 3) 0
  have d₁ := h.capacity (node i 3) 1
  have d₂ := h.capacity (node i 3) 2
  rw [at_c] at c₀ c₁
  rw [at_d] at d₀ d₁ d₂
  have hx : u (i,1) 2 = 0 := h.supported _ _ (by simp [graph,list])
  have hy : u (i,3) 2 = 0 := h.supported _ _ (by simp [graph,list])
  have hw : u (i,4) 0 = 0 := h.supported _ _ (by simp [graph,list])
  have := h.edge i 1
  have := h.edge i 2
  have := h.edge i 3
  have := h.edge i 4
  omega

theorem second_red (i : Fin k) :
    u (i,5) 0 ≤ 2*u (i,6) 1 + 2*loss b u i 0 + 2*loss b u i 1 +
      loss b u i 2 + loss b u i 3 + loss b u i 4 + 2*loss b u i 6 ∧
    2*u (i,6) 1 ≤ u (i,5) 0 + 2*loss b u i 0 + loss b u i 1 +
      2*loss b u i 2 + loss b u i 3 + 2*loss b u i 5 := by
  have a₀ := h.capacity (node i 0) 0
  have a₁ := h.capacity (node i 0) 1
  have a₂ := h.capacity (node i 0) 2
  have b₀ := h.capacity (node i 1) 0
  have b₁ := h.capacity (node i 1) 1
  have b₂ := h.capacity (node i 1) 2
  rw [at_a] at a₀ a₁ a₂
  rw [at_b] at b₀ b₁ b₂
  have hx : u (i,1) 2 = 0 := h.supported _ _ (by simp [graph,list])
  have hy : u (i,2) 1 = 0 := h.supported _ _ (by simp [graph,list])
  have hp : u (i,5) 2 = 0 := h.supported _ _ (by simp [graph,list])
  have hq : u (i,6) 0 = 0 := h.supported _ _ (by simp [graph,list])
  have := h.first_red i
  have := h.edge i 0
  have := h.edge i 1
  have := h.edge i 2
  have := h.edge i 5
  have := h.edge i 6
  omega

theorem connector (i : Fin k) :
    incoming u b i.castSucc ≤ u (i,5) 0 + loss b u i 5 ∧
    u (i,5) 0 ≤ incoming u b i.castSucc + loss b u i 7 + before b u i.castSucc := by
  have hp : u (i,5) 2 = 0 := h.supported _ _ (by simp [graph,list])
  have := h.edge i 5
  by_cases hi : i.val = 0
  · have hz : u (i,5) 1 = 0 := h.supported _ _ (by simp [graph,list,hi])
    simp only [incoming,Fin.val_castSucc,hi,lt_self_iff_false,↓reduceDIte]
    omega
  obtain ⟨j,he⟩ := previous i hi
  have h₀ := h.capacity (link i.castSucc) 0
  have h₁ := h.capacity (link i.castSucc) 1
  have h₂ := h.capacity (link i.castSucc) 2
  rw [internal _ _ _ _ he] at h₀ h₁ h₂
  rw [he,incoming_succ,before_succ]
  have hr : u (i,7) 1 = 0 := h.supported _ _ (by simp [graph,list])
  have := h.edge i 7
  have := h.edge j 6
  omega

theorem stage (i : Fin k) :
    mismatch (incoming u b) i ≤ 2*(∑ j, loss b u i j) + before b u i.castSucc := by
  have := h.second_red i
  have := h.connector i
  rw [mismatch,incoming_succ,Nat.dist,sum8]
  omega

end Loose

end QGCT.Gap.Cover.Separate.Lists.Dyadic
