module

public import QGCT.Gap.TwistCover

/-!
# The signed construction attains its integer threshold

Any integral assignment of complementary portions to arms
that gives each row its required sum supplies a cover.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Chain

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {r k N : ℕ}

open Lists.Dyadic.Twist

namespace Strip

variable {D : Strip k} {v : Pairs (Size k)} {o : Mode k}

structure Plan (D : Strip k) (N : ℕ) where
  part : Arm k → ℕ
  initial : part (0,true) = N
  total : ∀ a, part a + part (opposite a) = N
  row : ∀ i, part (D.pick (i,0)) + part (D.pick (i,1)) + part (D.pick (i,2)) = N

namespace Plan

variable (A : Plan D N)

def portion (p : Cell k) := A.part (D.pick p)

def quota : Index k → Quota
  | .inl i => ⟨A.part (i,true),A.part (i,false),0⟩
  | .inr (.inl i) => ⟨A.portion (i,0),A.portion (i,2),A.portion (i,1)⟩
  | .inr (.inr (p,j)) =>
    if j = 0 then ⟨N-A.portion p,A.portion p,0⟩ else ⟨A.portion p,N-A.portion p,0⟩

theorem total_quota (i : Index k) : (A.quota i).total = N := by
  rcases i with i|r|⟨p,j⟩
  · simpa [quota,Quota.total,opposite] using A.total (i,true)
  · have := A.row r
    simp [quota,Quota.total,portion]; omega
  have := A.total (D.pick p)
  by_cases he : j = 0 <;> simp [quota,Quota.total,he,portion] <;> omega

include A

theorem cover : ∃ v, Covers D.family N v ∧ v.card = N*Fintype.card (Index k) := by
  obtain ⟨v,hs,h⟩ := deliver D.block A.quota A.total_quota
  refine ⟨v,?_,hs⟩
  have main_le (a : Arm k) : A.part a ≤ amount v a := by
    obtain ⟨i,s⟩ := a
    have ht : Serves v (main i) ⟨A.part (i,true),A.part (i,false),0⟩ := h (central i)
    cases s
    · exact ht.2.1
    exact ht.1
  have low_le (p : Cell k) : A.portion p ≤ lowSide v p := by
    obtain ⟨i,j⟩ := p
    have ht : Serves v (lower i) ⟨A.portion (i,0),A.portion (i,2),A.portion (i,1)⟩ :=
      h (bottom i)
    fin_cases j
    · exact ht.1
    · exact ht.2.2
    change A.portion (i,2) ≤ num v (lo (i,2)) (lo (i,0))
    rw [num_symm]
    exact ht.2.1
  have hl (p) : Serves v (D.low p) ⟨N-A.portion p,A.portion p,0⟩ := h (bridge p 0)
  have hu (p) : Serves v (upperSide p) ⟨A.portion p,N-A.portion p,0⟩ := h (bridge p 1)
  have hh (p) : Serves v (D.high p) ⟨A.portion p,N-A.portion p,0⟩ := h (bridge p 2)
  intro T ht
  rcases mem_union.mp ht with ht | ht
  · obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    rw [Face.count]
    exact (A.total_quota i).symm.le.trans (h i).lower
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  rw [Face.count]
  rcases i with c | r | ⟨p,j⟩
  · exact A.initial.ge.trans ((main_le _).trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)))
  · change N ≤ (upper r).load v
    rw [high_sum]
    exact (A.row r).ge.trans
      (Nat.add_le_add (Nat.add_le_add (hu (r,0)).1 (hu (r,1)).1) (hu (r,2)).1)
  have hc := hl p
  have hd := hu p
  have he := hh p
  have h₁ := main_le (D.pick p)
  have h₂ := main_le (opposite (D.pick p))
  have h₃ := A.total (D.pick p)
  have h₄ := low_le p
  simp only [Serves,low,high,upperSide,amount,lowSide,portion] at hc hd he h₁ h₂ h₄
  fin_cases j <;> simp [test,lowTest,lowerLast,highTest,upperLast,Face.load] <;>
    try rw [num_symm v (arm _) (hub k)]
  all_goals omega

theorem batch : batchCost (outputs D.family) N = N * D.base := by
  obtain ⟨v,hv,he⟩ := A.cover
  exact le_antisymm (hv.upper.trans_eq (by rw [he,base,mul_add])) (D.lower_cost _)

end Plan

def plan {z : Path k} (h : Solution o N z) : Plan (twisted o) N where
  part a := if a.2 then z a.1 else N-z a.1
  initial := h.initial
  total a := by
    have := h.bound a.1
    cases ha : a.2 <;> simp [opposite,ha] <;> omega
  row i := by
    have ht := h.step i
    have := h.bound i.castSucc
    have := h.bound i.succ
    cases hi : o i <;> simp [twisted,digit,hi] at ht ⊢ <;> omega

end Strip

end QGCT.Gap.Cover.Separate.Chain
