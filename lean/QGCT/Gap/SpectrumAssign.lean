module

public import QGCT.Gap.SpectrumExtract

/-!
# Assigning the side weights from an integer solution

The three entries in a row now sum to the demand.
Every auxiliary triangle can be served using just these
values and their complements.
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

structure Plan (D : Table k) (N : ℕ) where
  t : Fin (k+1) → ℕ
  ok : D.system.Represents N t

namespace Plan

variable (A : Plan D N)

def portion (a : Arm k) := if a.2 then A.t a.1 else N - A.t a.1

def weight (p : Cell k) := A.portion (D.pick p)

theorem initial : A.portion (0,true) = N := A.ok.start

theorem complement (a : Arm k) : A.portion a + A.portion (opposite a) = N := by
  obtain ⟨i,s⟩ := a
  have := A.ok.bounded i
  cases s <;> simp [portion,opposite] <;> omega

theorem row (r : Fin k) :
    A.weight (r,0) + A.weight (r,1) + A.weight (r,2) = N := by
  have he : A.t (D.x r) + A.t (D.y r) = A.t (D.z r) := A.ok.add r
  have := A.ok.bounded (D.z r)
  simp [weight,pick,portion]
  omega

theorem bounded (p : Cell k) : A.weight p ≤ N :=
  (Nat.le_add_right _ _).trans_eq (A.complement (D.pick p))

def allocation : Index k → Quota
  | .inl i => ⟨A.t i,N-A.t i,0⟩
  | .inr (.inl r) => ⟨A.weight (r,0),A.weight (r,2),A.weight (r,1)⟩
  | .inr (.inr (p,j)) =>
    if j = 0 then ⟨N-A.weight p,A.weight p,0⟩ else ⟨A.weight p,N-A.weight p,0⟩

theorem total (i : Index k) : (A.allocation i).total = N := by
  rcases i with i|r|⟨p,j⟩
  · have := A.ok.bounded i
    simp [allocation,Quota.total]; omega
  · have := A.row r
    simp [allocation,Quota.total]; omega
  have := A.bounded p
  by_cases he : j = 0 <;> simp [allocation,Quota.total,he] <;> omega

def Fits (v : Pairs (Size k)) := ∀ i, Serves v (D.block i) (A.allocation i)

namespace Fits

variable {A} (h : A.Fits v)
include h

theorem primary (a : Arm k) : A.portion a ≤ amount v a := by
  obtain ⟨i,b⟩ := a
  have ht : Serves v (main i) ⟨A.t i,N-A.t i,0⟩ := h (central i)
  cases b
  · exact ht.2.1
  exact ht.1

theorem main_side (p : Cell k) : A.weight p ≤ lowSide v p := by
  obtain ⟨r,j⟩ := p
  have ht : Serves v (lower r) ⟨A.weight (r,0),A.weight (r,2),A.weight (r,1)⟩ := h (bottom r)
  fin_cases j
  · exact ht.1
  · exact ht.2.2
  change A.weight (r,2) ≤ num v (lo (r,2)) (lo (r,0))
  rw [num_symm]
  exact ht.2.1

theorem lower_link (p : Cell k) : Serves v (D.low p) ⟨N-A.weight p,A.weight p,0⟩ :=
  h (bridge p 0)

theorem upper_side (p : Cell k) : Serves v (upperSide p) ⟨A.weight p,N-A.weight p,0⟩ :=
  h (bridge p 1)

theorem upper_link (p : Cell k) : Serves v (D.high p) ⟨A.weight p,N-A.weight p,0⟩ :=
  h (bridge p 2)

end Fits

end Plan

end Table

end QGCT.Gap.Cover.Spectrum
