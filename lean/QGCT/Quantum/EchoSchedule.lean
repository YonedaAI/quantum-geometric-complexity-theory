module

public import QGCT.Quantum.EchoBand

/-!
# A finite schedule of well-separated shells
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

variable {V W I : Type} {r s t H D n q L b k : ℕ}
    {T : Finset ℕ}

open scoped Classical

/-- At each selected time all intermediate multiplicities occupy
a tiny fraction of the available sites. -/
def Schedule [Fintype V] (a : V → ℕ) (L n q r : ℕ) (T : Finset ℕ) :=
  ∀ t ∈ T, ∃ D, t+1+D ≤ r ∧
    (∀ u ∈ T, t < u → t+1+D ≤ u) ∧
    200*q*6^(t+1)*(band a D (hubs L r)).card ≤ n

private def probe (L s : ℕ) (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => max (probe L s B i) (hubs L (B (s+1+probe L s B i)))

/-- The radius bound is uniform over all finite sets and multiplicities.
This is a nested finite pigeonhole argument. No tail regularity is assumed. -/
theorem schedule_bound (q L j s : ℕ) :
    ∃ B : ℕ, ∀ {V : Type} [Fintype V] (a : V → ℕ) {n : ℕ}, Fintype.card V ≤ L*n →
      ∃ r ≤ B, ∃ T : Finset ℕ, T.card = j ∧ s ≤ r ∧
        (∀ t ∈ T, s ≤ t) ∧ Schedule a L n q r T := by
  induction j generalizing s with
  | zero =>
    refine ⟨s,?_⟩
    intro V _ a n hv
    exact ⟨s,le_rfl,∅,rfl,le_rfl,by simp,by simp [Schedule]⟩
  | succ j ih =>
    choose B hB using ih
    let f := probe L s B
    have hf : Monotone f := monotone_nat_of_le_succ fun i => le_max_left _ _
    let b := 200*q*6^(s+1)
    refine ⟨∑ i ∈ range (b*L+1), B (s+1+f i),?_⟩
    intro V _ a n hv
    obtain ⟨i,hi,hs⟩ := sparse_band a b f hf hv
    obtain ⟨r,hr,T,hT,h₁,h₂,h₃⟩ := hB (s+1+f i) a hv
    have h₄ : s ∉ T := fun h => by have := h₂ _ h;omega
    refine ⟨r,hr.trans (single_le_sum (f:=fun i => B (s+1+f i)) (fun _ _ => Nat.zero_le _) hi),
      insert s T,(card_insert_of_notMem h₄).trans (congrArg Nat.succ hT),by omega,?_,?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact le_rfl
      have := h₂ _ ht
      omega
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · refine ⟨f i,h₁,fun u hu h => h₂ _ ((mem_insert.mp hu).resolve_left h.ne'),?_⟩
      have hh : hubs L r ≤ f (i+1) := (hubs_mono L hr).trans (le_max_right _ _)
      apply le_trans _ hs
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro v h
      obtain ⟨h₅,h₆,h₇⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨h₅,h₆,h₇.trans hh⟩
    obtain ⟨D,h₅,h₆,h₇⟩ := h₃ _ ht
    refine ⟨D,h₅,?_,h₇⟩
    intro u hu h
    have := h₂ _ ht
    exact h₆ u ((mem_insert.mp hu).resolve_left (by omega)) h

end QGCT.Quantum.Echo
