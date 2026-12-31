module

public import QGCT.Gap.SpectrumTable

/-!
# Reading an integer solution from an optimal batch

At every row the three requested side weights sum to
exactly the demand. Choosing the complementary arm for
the result turns that equality into the prescribed addition.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Spectrum

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V E I : Type} {n m k b N M : ℕ}

open Separate Separate.Chain

namespace Table

variable {D : Table k} {v : Pairs (Size k)}

namespace Exact

variable (h : Exact D N v)
include h

theorem base (i : Index k) : (D.block i).load v = N :=
  D.bound.tight h.covers h.budget i

theorem side (i : Extra k) : N ≤ (D.test i).load v :=
  ((D.test i).count v) ▸ h.covers _ (D.included_test i)

theorem absent {x y : Fin (Size k)} (hc : Chain.code x y = none) : num v x y = 0 :=
  D.bound.absent h.covers h.budget hc

theorem central_le (i : Fin (k+1)) : amount v (i,true) + amount v (i,false) ≤ N := by
  have hh : (main i).load v = N := h.base (central i)
  simp only [main,Face.load] at hh
  unfold amount
  omega

theorem one : amount v (0,true) = N := by
  have hh : N ≤ (start k).load v := h.side (.inl ())
  obtain ⟨h₁,h₂⟩ := unowned_start k
  simp only [start,Face.load,h.absent h₁,h.absent h₂] at hh
  have ht := h.central_le 0
  unfold amount at ht ⊢
  omega

theorem low (p : Cell k) : N ≤ lowSide v p + amount v (opposite (D.pick p)) := by
  have hl : (D.low p).load v = N := h.base (bridge p 0)
  have hg : N ≤ (D.lowTest p).load v := h.side (.inr (.inr (p,0)))
  have ht : N ≤ (lowerLast p).load v := h.side (.inr (.inr (p,1)))
  obtain ⟨he,hf,_⟩ := unowned p
  simp only [Table.low,lowTest,lowerLast,Face.load,h.absent he,h.absent hf] at hl hg ht
  rw [num_symm v (arm _) (hub k)] at hg
  unfold lowSide amount
  omega

theorem high (p : Cell k) : highSide v p ≤ amount v (D.pick p) := by
  have hl : (D.high p).load v = N := h.base (bridge p 2)
  have hu : (upperSide p).load v = N := h.base (bridge p 1)
  have hg : N ≤ (D.highTest p).load v := h.side (.inr (.inr (p,2)))
  have ht : N ≤ (upperLast p).load v := h.side (.inr (.inr (p,3)))
  obtain ⟨_,_,he,hf⟩ := unowned p
  simp only [Table.high,upperSide,highTest,upperLast,Face.load,h.absent he,h.absent hf] at hl hu hg ht
  rw [num_symm v (arm _) (hub k)] at hg
  unfold highSide amount
  omega

theorem equation (r : Fin k) :
    amount v (D.x r,true) + amount v (D.y r,true) = amount v (D.z r,true) := by
  have hl : (lower r).load v = N := h.base (bottom r)
  have hu : N ≤ (upper r).load v := h.side (.inr (.inl r))
  rw [low_sum] at hl
  rw [high_sum] at hu
  have h₁ := h.low (r,0)
  have h₂ := h.low (r,1)
  have h₃ := h.low (r,2)
  have g₁ := h.high (r,0)
  have g₂ := h.high (r,1)
  have g₃ := h.high (r,2)
  simp [pick,opposite] at h₁ h₂ h₃ g₁ g₂ g₃
  have := h.central_le (D.x r)
  have := h.central_le (D.y r)
  have := h.central_le (D.z r)
  omega

theorem accepts : D.system.Accepts N := by
  refine ⟨fun i => amount v (i,true),?_,h.one,h.equation⟩
  intro i
  exact (Nat.le_add_right _ _).trans (h.central_le i)

end Exact

end Table

end QGCT.Gap.Cover.Spectrum
