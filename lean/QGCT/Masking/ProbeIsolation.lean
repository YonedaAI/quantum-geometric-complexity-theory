module

public import QGCT.Masking.ProbePositive

/-!
# Isolating one discrepant normalized row

Among at most 2^k different binary words one word is singled out
by at most k coordinates, by following the smaller nonempty branch.
With a shared anchor added, adjacent sign comparisons along a simple
path suffice to distinguish the same word.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

namespace Positions.Stencil

variable {X : Type*} {k : ℕ} {S : Finset (X → Bool)}

theorem isolate [DecidableEq X] (hs : S.Nonempty) (hc : S.card ≤ 2^k) :
    ∃ r ∈ S, ∃ D : Finset X, D.card ≤ k ∧
      ∀ s ∈ S, (∀ x ∈ D, r x = s x) → r = s := by
  classical
  induction k generalizing S with
  | zero =>
    obtain ⟨r,hr⟩ := hs
    exact ⟨r,hr,∅,by simp,fun _ h _ => card_le_one.mp (by simpa using hc) _ hr _ h⟩
  | succ k ih =>
    by_cases hh : S.card ≤ 2^k
    · obtain ⟨r,hr,D,hd,hD⟩ := ih hs hh
      exact ⟨r,hr,D,hd.trans (Nat.le_succ _),hD⟩
    have hn : 1 < S.card := by
      have hp : 0 < 2^k := by positivity
      omega
    obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp hn
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
    have split : ∃ b : Bool, (S.filter fun r => r x = b).Nonempty ∧
        (S.filter fun r => r x = b).card ≤ 2^k := by
      let A := S.filter fun r => r x = true
      let B := S.filter fun r => r x = false
      have he : A.card + B.card = S.card := by
        simpa [A,B] using card_filter_add_card_filter_not (s := S) (fun r => r x = true)
      have hA : A.Nonempty := by
        by_cases h : u x = true
        · exact ⟨u,mem_filter.mpr ⟨hu,h⟩⟩
        exact ⟨v,mem_filter.mpr ⟨hv,by grind⟩⟩
      have hB : B.Nonempty := by
        by_cases h : u x = false
        · exact ⟨u,mem_filter.mpr ⟨hu,h⟩⟩
        exact ⟨v,mem_filter.mpr ⟨hv,by grind⟩⟩
      rw [pow_succ] at hc
      by_cases h : A.card ≤ 2^k
      · exact ⟨true,hA,h⟩
      exact ⟨false,hB,show B.card ≤ 2^k by omega⟩
    obtain ⟨b,hb,hc⟩ := split
    obtain ⟨r,hr,D,hd,hD⟩ := ih hb hc
    obtain ⟨hr,hx⟩ := mem_filter.mp hr
    refine ⟨r,hr,insert x D,(card_insert_le _ _).trans (Nat.add_le_add_right hd _),?_⟩
    intro s hs he
    exact hD s (mem_filter.mpr ⟨hs,(he x (mem_insert_self _ _)).symm.trans hx⟩)
      fun y hy => he y (mem_insert_of_mem hy)

def step {d : ℕ} (z : Fin (d+1) → X) (r s : X → Bool) (i : Fin d) : ℤ :=
  zs (r (z i.castSucc)) * zs (s (z i.castSucc)) + zs (r (z i.succ)) * zs (s (z i.succ))

theorem step_self {d : ℕ} (z : Fin (d+1) → X) (r : X → Bool) :
    step z r r = fun _ => 2 := by funext; simp [step]

theorem step_constant {d : ℕ} {z : Fin (d+1) → X} {r s : X → Bool}
    (h : ∀ i, step z r s i ≠ 0) (a b : Fin (d+1)) :
    (r (z a) = s (z a) ↔ r (z b) = s (z b)) := by
  have hh (i : Fin (d+1)) : r (z 0) = s (z 0) ↔ r (z i) = s (z i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      apply ih.trans
      have he := h i
      unfold step at he
      generalize r (z i.castSucc) = a₀, s (z i.castSucc) = b₀,
        r (z i.succ) = a₁, s (z i.succ) = b₁ at *
      cases a₀ <;> cases b₀ <;> cases a₁ <;> cases b₁ <;> norm_num at *
  exact (hh a).symm.trans (hh b)

end Positions.Stencil

end QGCT.Masking
