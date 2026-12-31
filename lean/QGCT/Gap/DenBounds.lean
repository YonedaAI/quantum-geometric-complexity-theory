module

public import QGCT.Gap.DenOwner

/-!
# Transmitting lower and upper bounds through the triangles

One link forces a lower side plus the complementary input
to reach N. The other link bounds an upper side by the
input itself. All inequalities follow from exact saturation
of the designated triangles and vanishing of unused sides.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Chain

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A F G : Family n} {T : Triple n} {D : Pair n} {w : Triple n → ℕ}



variable {v : Pairs (Size k)}

def amount (v : Pairs (Size k)) (a : Arm k) := num v (hub k) (arm a)

def lowSide (v : Pairs (Size k)) (p : Cell k) := num v (lo p) (lo (next p))

def highSide (v : Pairs (Size k)) (p : Cell k) := num v (hi p) (hi (next p))

theorem low_sum (v : Pairs (Size k)) (r : Fin k) :
    (lower r).load v = lowSide v (r,0) + lowSide v (r,1) + lowSide v (r,2) := by
  change num v (lo (r,0)) (lo (r,1)) + num v (lo (r,0)) (lo (r,2)) +
      num v (lo (r,1)) (lo (r,2)) =
    num v (lo (r,0)) (lo (r,1)) + num v (lo (r,1)) (lo (r,2)) + num v (lo (r,2)) (lo (r,0))
  rw [num_symm v (lo (r,2)) (lo (r,0)),Nat.add_right_comm]

theorem high_sum (v : Pairs (Size k)) (r : Fin k) :
    (upper r).load v = highSide v (r,0) + highSide v (r,1) + highSide v (r,2) := by
  change num v (hi (r,0)) (hi (r,1)) + num v (hi (r,0)) (hi (r,2)) +
      num v (hi (r,1)) (hi (r,2)) =
    num v (hi (r,0)) (hi (r,1)) + num v (hi (r,1)) (hi (r,2)) + num v (hi (r,2)) (hi (r,0))
  rw [num_symm v (hi (r,2)) (hi (r,0)),Nat.add_right_comm]

structure Tight (N : ℕ) (v : Pairs (Size k)) : Prop where
  covers : Covers (requests k) N v
  bound : v.card ≤ N * Fintype.card (Index k)

namespace Tight

variable (h : Tight N v)
include h

theorem base (i : Index k) : (anchor i).load v = N :=
  (packing k).tight h.covers h.bound i

theorem side (i : Extra k) : N ≤ (extra i).load v :=
  ((extra i).count v) ▸ h.covers _ (requested_extra i)

theorem absent {x y : Fin (Size k)} (hc : code x y = none) : num v x y = 0 :=
  (packing k).absent h.covers h.bound hc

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

theorem low (p : Cell k) : N ≤ lowSide v p + amount v (opposite (rail p)) := by
  have hl : (lowerLink p).load v = N := h.base (bridge p 0)
  have hg : N ≤ (lowerFirst p).load v := h.side (.inr (.inr (p,0)))
  have ht : N ≤ (lowerLast p).load v := h.side (.inr (.inr (p,1)))
  obtain ⟨he,hf,_⟩ := unowned p
  simp only [lowerLink,lowerFirst,lowerLast,Face.load,h.absent he,h.absent hf] at hl hg ht
  rw [num_symm v (arm _) (hub k)] at hg
  unfold lowSide amount
  omega

theorem high (p : Cell k) : highSide v p ≤ amount v (rail p) := by
  have hl : (upperLink p).load v = N := h.base (bridge p 2)
  have hu : (upperSide p).load v = N := h.base (bridge p 1)
  have hg : N ≤ (upperFirst p).load v := h.side (.inr (.inr (p,2)))
  have ht : N ≤ (upperLast p).load v := h.side (.inr (.inr (p,3)))
  obtain ⟨_,_,he,hf⟩ := unowned p
  simp only [upperLink,upperSide,upperFirst,upperLast,Face.load,h.absent he,h.absent hf] at hl hu hg ht
  rw [num_symm v (arm _) (hub k)] at hg
  unfold highSide amount
  omega

theorem half (r : Fin k) : amount v (r.castSucc,true) = 2*amount v (r.succ,true) := by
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
  simp [rail,opposite] at h₁ h₂ h₃ g₁ g₂ g₃
  have := h.central_le r.castSucc
  have := h.central_le r.succ
  omega

theorem scale (i : Fin (k+1)) : N = 2^i.val * amount v (i,true) := by
  induction i using Fin.induction with
  | zero => simp [h.one]
  | succ i ih =>
    rw [ih,h.half,Fin.val_succ,Fin.val_castSucc,pow_succ,Nat.mul_assoc]

theorem divides : 2^k ∣ N := ⟨_,h.scale (Fin.last k)⟩

end Tight

end QGCT.Gap.Cover.Separate.Chain
