module

public import QGCT.Gap.ArcInsurance

/-!
# Covering the exceptional cost

A first impure wire is outside the target. Its auxiliary
cost is at most the number of outputs and the root average
has at least one unit of slack. All other gates cost at
most one auxiliary unit.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Arc.Products

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {F : Finset (Finset (Fin n))} {A B : Finset (Fin n)} {i j : Fin n}
  {G : SimpleGraph (Fin n)}

open SimpleGraph

theorem done_step (F : Finset (Finset (Fin n))) (S : Pool n) (f : BooleanFunction n) :
    (tags F Done (insert f S)).card ≤ (tags F Done S).card + 1 := by
  apply tags_step
  intro A _ he B _ hh
  exact distinct n ((Eq.symm he).trans hh)

theorem done_saved (hf : f ∉ goals F) :
    (tags F Done (insert f S)).card ≤ (tags F Done S).card :=
  tags_saved fun A ha he => (hf ⟨A,ha,Eq.symm he⟩).elim

theorem value_first (hf : f ∉ goals F) : value F (insert f S) ≤ value F S + F.card := by
  have he : (tags F (Held F) (insert f S)).card ≤ F.card := card_le_card fun _ ha => (mem_tags.mp ha).1
  unfold value
  have := done_saved (S:=S) hf
  omega

theorem value_later (hp : ¬ ∀ g ∈ S, Clean F g) (f : BooleanFunction n) :
    value F (insert f S) ≤ value F S + 1 := by
  push Not at hp
  obtain ⟨g,hg,hn⟩ := hp
  have he : (tags F (Held F) (insert f S)).card ≤ (tags F (Held F) S).card :=
    tags_saved fun A ha _ => mem_tags.mpr ⟨ha,g,hg,.inr (.inr hn)⟩
  unfold value
  have := done_step F S f
  omega

theorem value_clean (hf : f ∉ goals F) (hc : Clean F f) :
    value F (insert f S) ≤ value F S + 1 := by
  have hh (A) (ha : A ∈ F) (he : Held F A f) : f = positive A :=
    (he.resolve_left fun h => hf ⟨A,ha,h.symm⟩).resolve_right fun h => h hc
  have hu : (tags F (Held F) (insert f S)).card ≤ (tags F (Held F) S).card + 1 :=
    tags_step fun A ha he B hb hg =>
      pos_injective n ((hh A ha he).symm.trans (hh B hb hg))
  unfold value
  have := done_saved (S:=S) hf
  omega

namespace Clutter

variable (h : Clutter F)
include h

theorem value_target (hp : ∀ f ∈ S, Clean F f) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S)
    (hf : applyGate o v ∈ goals F) :
    value F (insert (applyGate o v) S) ≤ value F S + 1 := by
  let f := applyGate o v
  have hu : (tags F (Held F) (insert f S)).card ≤ (tags F (Held F) S).card := by
    apply tags_saved
    intro A ha he
    apply mem_tags.mpr
    refine ⟨ha,?_⟩
    rcases he with he|he|he
    · rcases h.witness_gate ha hp o v hv he with ht|ht
      · exact ⟨term A,ht,.inl rfl⟩
      exact ⟨positive A,ht,.inr (.inl rfl)⟩
    · have hw : (test n).Wrong f := h.demand.wrong _ hf
      rw [he] at hw
      simp [Screen.Wrong,test,positive] at hw
    exact (he (clean_goal hf)).elim
  change value F (insert f S) ≤ _
  unfold value
  have := done_step F S f
  omega

theorem value_step (S : Pool n) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    value F (insert (applyGate o v) S) ≤ value F S + 1 ∨
      applyGate o v ∉ goals F ∧ Covered (test n) S (applyGate o v) := by
  by_cases hp : ∀ f ∈ S, Clean F f
  · by_cases hf : applyGate o v ∈ goals F
    · exact .inl (h.value_target hp o v hv hf)
    by_cases hc : Clean F (applyGate o v)
    · exact .inl (value_clean hf hc)
    exact .inr ⟨hf,covered_first hp o v hv hc⟩
  exact .inl (value_later hp _)

end Clutter

end QGCT.Gap.Library.Arc.Products
