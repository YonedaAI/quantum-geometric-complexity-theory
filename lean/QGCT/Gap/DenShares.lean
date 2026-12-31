module

public import QGCT.Gap.DenQuota

/-!
# Integral shares at demand two to the chain length

Use 2^(k−i) on the positive arm at position i.
Every lower triangle has two equal sides and the
complement of their sum on its third side.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Chain

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A F G : Family n} {T : Triple n} {D : Pair n} {w : Triple n → ℕ}



variable {v : Pairs (Size k)}

def share (i : Fin (k+1)) := 2^(k - i.val)
def portion (a : Arm k) := if a.2 then share a.1 else 2^k - share a.1
def weight (p : Cell k) := portion (rail p)

theorem share_bound (i : Fin (k+1)) : share i ≤ 2^k :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)

theorem share_start (k : ℕ) : share (k:=k) 0 = 2^k := by simp [share]

theorem share_half (r : Fin k) : share r.castSucc = 2 * share r.succ := by
  have he : k - r.castSucc.val = k - r.succ.val + 1 := by simp; omega
  rw [share,share,he,pow_succ']

theorem portion_sum (r : Arm k) : portion r + portion (opposite r) = 2^k := by
  obtain ⟨i,b⟩ := r
  have := share_bound i
  cases b <;> simp [portion,opposite] <;> omega

theorem weight_sum (r : Fin k) :
    weight (r,0) + weight (r,1) + weight (r,2) = 2^k := by
  have := share_bound r.castSucc
  have := share_half r
  simp [weight,rail,portion]
  omega

theorem weight_bound (p : Cell k) : weight p ≤ 2^k := by
  unfold weight
  have := portion_sum (rail p)
  omega

def quota : Index k → Quota
  | .inl i => ⟨share i,2^k - share i,0⟩
  | .inr (.inl r) => ⟨weight (r,0),weight (r,2),weight (r,1)⟩
  | .inr (.inr (p,j)) =>
    if j = 0 then ⟨2^k-weight p,weight p,0⟩ else ⟨weight p,2^k-weight p,0⟩

theorem quota_total (i : Index k) : (quota i).total = 2^k := by
  rcases i with i|r|⟨p,j⟩
  · have := share_bound i
    simp [quota,Quota.total]; omega
  · have := weight_sum r
    simp [quota,Quota.total]; omega
  have := weight_bound p
  by_cases he : j = 0 <;> simp [quota,Quota.total,he] <;> omega

def Realizes (v : Pairs (Size k)) := ∀ i, Serves v (anchor i) (quota i)

namespace Realizes

variable (h : Realizes v)
include h

theorem primary (a : Arm k) : portion a ≤ amount v a := by
  obtain ⟨i,b⟩ := a
  have ht : Serves v (main i) ⟨share i,2^k-share i,0⟩ := h (central i)
  cases b
  · exact ht.2.1
  exact ht.1

theorem main_side (p : Cell k) : weight p ≤ lowSide v p := by
  obtain ⟨r,j⟩ := p
  have ht : Serves v (lower r) ⟨weight (r,0),weight (r,2),weight (r,1)⟩ := h (bottom r)
  fin_cases j
  · exact ht.1
  · exact ht.2.2
  change weight (r,2) ≤ num v (lo (r,2)) (lo (r,0))
  rw [num_symm]
  exact ht.2.1

theorem lower_link (p : Cell k) : Serves v (lowerLink p) ⟨2^k-weight p,weight p,0⟩ :=
  h (bridge p 0)

theorem upper_side (p : Cell k) : Serves v (upperSide p) ⟨weight p,2^k-weight p,0⟩ :=
  h (bridge p 1)

theorem upper_link (p : Cell k) : Serves v (upperLink p) ⟨weight p,2^k-weight p,0⟩ :=
  h (bridge p 2)

end Realizes

end QGCT.Gap.Cover.Separate.Chain
