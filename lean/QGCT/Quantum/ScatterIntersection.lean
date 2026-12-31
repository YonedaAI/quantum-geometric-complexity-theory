module

public import QGCT.Quantum.ScatterDegrees

/-!
# Simultaneously embedding intersection on all partitions

The selected slot computes the disjunction of the active pairs.
Every other slot and the original six-role test are disabled. The
chosen permutation is independent of both inputs to the intersection
problem.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv

namespace QGCT.Quantum.Scatter

open QGCT.Quantum.Switch QGCT.Quantum.Shield

variable {m : ℕ} {D T : Finset (Fin (m*m))} {u v : Fin m} {i j : Fin 20}

open QGCT.Quantum.Panel

variable {x y : BitString (m*m)} {k l : Fin 16}

/-- The same simultaneous split condition as in the Hamiltonicity
embedding, strengthened from denominator 31 to 30. -/
def AllCuts (f : BooleanFunction (m*m)) : Prop :=
  ∀ D : Finset (Fin (m*m)), ∃ n, Token.small D ≤ 30*n ∧
    ∃ E : Finset (Fin n) → BitString (m*m), ∀ X Y,
      f (mix D (E X) (E Y)) = true ↔ ¬Disjoint X Y

namespace Blocks

variable (B : Blocks m)

variable {w : B.Point i → Bool}

lemma reject (i k) (w : B.Point i → Bool) : accept m (B.graph i k w) = false := by
  have h : test m (B.graph i k w) = false := by
    apply test_off
    intro r hr v hv
    obtain ⟨ha,hb⟩ := hub_iff.mp hv
    by_cases hp : v ∈ B.pair i k
    · have := B.into_hubs (w:=w) hp
      omega
    have := B.out_bound (w:=w) hp
    omega
  have h' : test m (reverse (B.graph i k w)) = false := by
    apply test_off
    intro r hr v hv
    rw [hub_iff,reverse_neighbors,reverse_neighbors,Bool.not_true,Bool.not_false] at hv
    by_cases hp : v = B.sink i
    · subst v
      have := B.out_sink i k w
      omega
    have := B.in_bound (k:=k) (w:=w) hp
    omega
  rw [accept,h,h']
  rfl

lemma reverse_inactive (i k) (w : B.Point i → Bool) :
    B.scan (reverse (B.graph i k w)) = false := by
  have hs (v) (hv : reaches false (some 5) v (reverse (B.graph i k w)) = true) :
      v = B.sink i := by
    rw [high ((by decide : 11 ≤ 20).trans B.room),reverse_neighbors,Bool.not_false] at hv
    by_contra he
    have := B.in_bound (k:=k) (w:=w) he
    omega
  exact B.low fun _ _ hv hu => (hs _ hv).trans (hs _ hu).symm

lemma read (i k) (w : B.Point i → Bool) :
    B.predicate (B.graph i k w) = true ↔ ∃ a, w a = true ∧ w (B.perms i k a) = true := by
  rw [predicate,B.reject,B.positive,B.reverse_inactive,Bool.false_or,Bool.true_and,
    Bool.or_false,B.scan_iff]
  constructor
  · rintro ⟨j,l,h₁,h₂,h₃⟩
    have he : j = i := B.disjoint (B.anchor_mem _) (B.pair_sub _ _ (B.high_iff.mp h₁))
    subst j
    have hl : l = k := by
      rcases mem_insert.mp (B.high_iff.mp h₂) with h|h
      · exact False.elim (B.anchor_ne _ _ _ h.symm)
      exact B.select_inj i (mem_singleton.mp h)
    subst l
    simpa only [B.sample_iff,B.entry] using h₃
  intro he
  exact ⟨i,k,B.high_iff.mpr (mem_insert_self _ _),B.high_iff.mpr (by simp [pair]),
    by simpa only [B.sample_iff,B.entry] using he⟩

theorem all_cuts : AllCuts B.predicate := by
  intro D
  obtain ⟨i,k,M,hm,hc⟩ := B.coverage D
  obtain ⟨E,he⟩ := hm.encode
  refine ⟨M.card,hc,fun X => B.graph i k (E X),fun X Y => ?_⟩
  rw [B.mixing,B.read]
  exact he X Y

end Blocks

end QGCT.Quantum.Scatter
