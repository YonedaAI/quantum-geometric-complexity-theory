module

public import QGCT.Gap.DenLink

/-!
# Forced relations in any tight coloring

At a degree-three vertex the sum of incident edge weights
is three budgets, hence every one of the three colors is
saturated. At the two-color vertex the two available colors
are likewise saturated.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {b k : ℕ}

variable {u : Edge k → Color → ℕ}

def incoming (u : Edge k → Color → ℕ) (b : ℕ) (i : Fin (k+1)) :=
  if h : 0 < i.val then u (⟨i.val-1,by omega⟩,6) 1 else b

@[simp] theorem incoming_zero (u : Edge k → Color → ℕ) (b : ℕ) : incoming u b 0 = b :=
  by simp [incoming]

@[simp] theorem incoming_succ (u : Edge k → Color → ℕ) (b : ℕ) (i : Fin k) :
    incoming u b i.succ = u (i,6) 1 := by simp [incoming]

variable (h : (graph k).Coloring b u)

include h

theorem row (i : Fin k) (j : Fin 8) :
    u (i,j) 0 + u (i,j) 1 + u (i,j) 2 = b := by rw [← row_sum,h.exact]

theorem sat {v : Vertex k} (e f g : Edge k)
    (he : ∀ c, (graph k).port u v c = u e c + u f c + u g c) (c : Color) :
    u e c + u f c + u g c = b := by
  obtain ⟨i,j⟩ := e
  obtain ⟨r,s⟩ := f
  obtain ⟨p,q⟩ := g
  have hx (t : Color) : u (i,j) t + u (r,s) t + u (p,q) t ≤ b :=
    (he t).symm.le.trans (h.capacity v t)
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have := row h i j
  have := row h r s
  have := row h p q
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> decide
  rcases hc with rfl | rfl | rfl <;> omega

theorem match_red (i : Fin k) : u (i,1) 0 = u (i,2) 0 := by
  have h₀ := h.capacity (node i 2) 0
  have h₁ := h.capacity (node i 2) 1
  rw [at_c] at h₀ h₁
  have hz := sat h _ _ _ (at_d u i) 0
  have hx : u (i,1) 2 = 0 := h.supported _ _ (by simp [graph,list])
  have hy : u (i,3) 2 = 0 := h.supported _ _ (by simp [graph,list])
  have hw : u (i,4) 0 = 0 := h.supported _ _ (by simp [graph,list])
  have := row h i 1
  have := row h i 3
  omega

theorem double (i : Fin k) : u (i,5) 0 = 2 * u (i,6) 1 := by
  have h₀ := sat h _ _ _ (at_a u i) 0
  have h₂ := sat h _ _ _ (at_a u i) 2
  have g₀ := sat h _ _ _ (at_b u i) 0
  have g₂ := sat h _ _ _ (at_b u i) 2
  have hx : u (i,1) 2 = 0 := h.supported _ _ (by simp [graph,list])
  have hy : u (i,2) 1 = 0 := h.supported _ _ (by simp [graph,list])
  have hp : u (i,5) 2 = 0 := h.supported _ _ (by simp [graph,list])
  have hq : u (i,6) 0 = 0 := h.supported _ _ (by simp [graph,list])
  have := match_red h i
  have := row h i 2
  have := row h i 6
  omega

theorem transfer (i : Fin k) : incoming u b i.castSucc = u (i,5) 0 := by
  have hp : u (i,5) 2 = 0 := h.supported _ _ (by simp [graph,list])
  have := row h i 5
  by_cases hi : i.val = 0
  · have hz : u (i,5) 1 = 0 := h.supported _ _ (by simp [graph,list,hi])
    simp [incoming,hi]
    omega
  obtain ⟨j,he⟩ := previous i hi
  rw [he,incoming_succ]
  have hs := sat h _ _ _ (fun c => internal u c i j he) 1
  have hr : u (i,7) 1 = 0 := h.supported _ _ (by simp [graph,list])
  omega

theorem divide_at (r : Fin (k+1)) : b = 2^r.val * incoming u b r := by
  induction r using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [ih,transfer h,double h,Fin.val_castSucc,Fin.val_succ,pow_succ,Nat.mul_assoc,incoming_succ]

theorem forced : 2^k ∣ b := ⟨_,divide_at h (Fin.last k)⟩

end QGCT.Gap.Cover.Separate.Lists.Dyadic
