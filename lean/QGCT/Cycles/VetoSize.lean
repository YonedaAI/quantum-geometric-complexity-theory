module

public import QGCT.Cycles.Veto

/-!
# A universal block of hidden choices has linear row cost

For g vertices, p hyperedges, a total premise occurrences and h hidden
choices the fixed pool uses at most 8g+20p+12a+32h+20 rows.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Veto

open Closure Checks Marking
variable {V P H : Type*}

variable {C : Gates α V P} {Z : H → Bool → V} {y : H → Bool}
  {A : Set V} {b : V → Bool}

variable [Fintype V] [Fintype P] [Fintype H]

omit [Fintype P] [Fintype H] in
theorem choice_incidence (C : Gates α V P) (Z : H → Bool → V) (i : H) :
    Fintype.card (Incident (rules C Z) (some (.inr i))) ≤ 2 := by
  let f : Bool → Incident (rules C Z) (some (.inr i)) :=
    fun c => ⟨Z i c,by cases c <;> simp [rules]⟩
  have hf : Function.Surjective f := by
    intro v
    have hm : ∃ c, Z i c=v.val := by
      by_contra hn
      apply v.property
      exact ite_eq_right hn
    obtain ⟨c,hc⟩ := hm
    exact ⟨c,Subtype.ext hc⟩
  simpa only [Fintype.card_bool] using Fintype.card_le_of_surjective f hf

theorem incidence_bound (C : Gates α V P) (Z : H → Bool → V) :
    occurrences (rules C Z) ≤ 1 + (C.arity + Fintype.card P + 2*Fintype.card H) := by
  rw [occurrences,Fintype.sum_option,Fintype.sum_sum_type]
  apply Nat.add_le_add C.output_incidence
  apply Nat.add_le_add
  · have h : ∑ p, Fintype.card (Incident (rules C Z) (some (Sum.inl p))) ≤
        ∑ p, (Fintype.card (C.premise p) + 1) :=
      Finset.sum_le_sum fun p _ => C.edge_incidence p
    simpa [Gates.arity,Finset.sum_add_distrib] using h
  have h := Finset.sum_le_sum (s:=univ) (fun i _ => choice_incidence C Z i)
  simpa [mul_comm] using h

def count (C : Gates α V P) (Z : H → Bool → V) :=
  Fintype.card (Used (rules C Z)) + fixedExpense (rules C Z)

def base (C : Gates α V P) (Z : H → Bool → V) := fixedExpense (rules C Z)

theorem count_bound (C : Gates α V P) (Z : H → Bool → V) :
    count C Z ≤ 8*Fintype.card V+20*Fintype.card P+12*C.arity+32*Fintype.card H+20 := by
  have h := compact_bound (rules C Z)
  rw [Fintype.card_option,Fintype.card_sum] at h
  have h' := incidence_bound C Z
  unfold count fixedExpense
  omega

theorem base_bound (C : Gates α V P) (Z : H → Bool → V) : base C Z ≤ count C Z := by
  unfold base count
  omega

universe u

theorem linear_price (C : Gates α V P) (Z : H → Bool → V) :
    ∃ E : Form α (Fin (count C Z)), ∀ (K : Type u) [Field K],
      Realizes K E.pool (base C Z) (universal C Z) := by
  obtain ⟨M,hM⟩ := compact_price.{u} (rules C Z)
  have he (K : Type u) [Field K] (S : Set α) :
      IsLeast (ranks K M S) (base C Z + if universal C Z S then 1 else 0) := by
    obtain ⟨hb,hp⟩ := fallback C Z S
    have h := hM K S none _ hb hp
    simp only [rules_iff,ite_not] at h
    unfold base fixedExpense
    convert! h using 2
  obtain ⟨E,hE⟩ := normalized (he (ULift.{u} ℚ) Set.univ).1
  refine ⟨E,fun K _ S => ?_⟩
  change IsLeast (ranks K E.pool S) _
  rw [same_ranks (hE S)]
  exact he K S

end Veto

end Switching

end QGCT.Cycles
