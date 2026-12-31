module

public import QGCT.Gap.GuardDrop

/-!
# Local simulation with residual-variation credits

When both parents survive and the result survives,
any change at the designated pair of rows has already
appeared in a parent. Otherwise the disappearing gate
can pay for its own new credit.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Drop

variable {ρ : BitString r → BitString n} {a b : BitString n}
  {S V : Pool n} {x y : Wire n} {j : Option (Wire n)}


variable {o : Op} {v : Fin (signature.Arity o) → Wire n}

theorem kept_step (ρ : BitString r → BitString n) (S : Pool n) (f : Wire n) :
    kept ρ (insert f S) ⊆ insert (f ∘ ρ) (kept ρ S) := by
  rintro _ ⟨g,hg,ha,rfl⟩
  rcases Set.mem_insert_iff.mp hg with rfl|hg
  · exact Set.mem_insert _ _
  exact Set.mem_insert_of_mem _ ⟨_,hg,ha,rfl⟩

theorem kept_flat (hf : Flat ρ f) (hs : ¬Static f) :
    kept ρ (insert f S) ⊆ kept ρ S := by
  rintro _ ⟨g,hg,ha,rfl⟩
  rcases Set.mem_insert_iff.mp hg with rfl|hg
  · exact (ha.elim (fun h => h hf) hs).elim
  exact ⟨_,hg,ha,rfl⟩

theorem variation_parent (h : applyGate o v a ≠ applyGate o v b) :
    ∃ i, v i a ≠ v i b := by
  by_contra! hh
  exact h (congrArg (interpretation o)
    (show (fun i => v i a) = (fun i => v i b) from funext hh))

theorem prior (hv : ∀ i, v i ∈ S) (hl : ¬Flat ρ (applyGate o v))
    (hp : ∀ i, ¬Flat ρ (v i)) (a b : BitString n) :
    credits ρ a b (insert (applyGate o v) S) ⊆ credits ρ a b S := by
  intro j hj
  obtain ⟨z,hz,he⟩ := mem_credits.mp hj
  rcases Set.mem_insert_iff.mp hz with rfl|hz
  · cases j with
    | none =>
      obtain ⟨i,hi⟩ := variation_parent he.2
      exact mem_credits.mpr ⟨_,hv i,hp i,hi⟩
    | some w => exact (hl he.2.1).elim
  exact mem_credits.mpr ⟨_,hz,he⟩

theorem no_static (hs : Static f) (ρ : BitString r → BitString n) (a b : BitString n) :
    credits ρ a b (insert f S) ⊆ credits ρ a b S := by
  intro j hj
  obtain ⟨z,hz,he⟩ := mem_credits.mp hj
  rcases Set.mem_insert_iff.mp hz with rfl|hz
  · cases j with
    | none => exact (he.1 (static_flat hs _)).elim
    | some w => exact (he.2.2.1 hs).elim
  exact mem_credits.mpr ⟨_,hz,he⟩

theorem gate (ρ : BitString r → BitString n) (a b : BitString n) (S : Pool n)
    (o : Op) (v : Fin (signature.Arity o) → Wire n) (hv : ∀ i, v i ∈ S) :
    ∃ d, Run (rules r) {kept ρ S} {kept ρ (insert (applyGate o v) S)} d ∧
      d + (credits ρ a b (insert (applyGate o v) S)).card ≤ 1 + (credits ρ a b S).card := by
  have remove (he : kept ρ (insert (applyGate o v) S) ⊆ kept ρ S) :
      ∃ d, Run (rules r) {kept ρ S} {kept ρ (insert (applyGate o v) S)} d ∧
      d + (credits ρ a b (insert (applyGate o v) S)).card ≤ 1 + (credits ρ a b S).card :=
    ⟨0,discard_run he,by have := one_credit ρ a b S (applyGate o v); omega⟩
  by_cases hs : Static (applyGate o v)
  · obtain ⟨c,hc⟩ := hs
    have he := kept_step ρ S (applyGate o v)
    rw [hc] at he
    have hu := gate_run (kept ρ S) (.const c) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    refine ⟨1,?_,Nat.add_le_add_left (card_le_card (no_static ⟨_,hc⟩ ρ a b)) 1⟩
    rw [hc]
    exact hu.trans (discard_run he)
  by_cases hf : Flat ρ (applyGate o v)
  · exact remove (kept_flat hf hs)
  by_cases hh : ∃ i, Flat ρ (v i)
  · obtain ⟨i,hi⟩ := (simplify hh).resolve_left hf
    have hl : ¬Flat ρ (v i) := fun ha =>
      hf (fun s => (congrFun hi s).trans ((ha s).trans (congrFun hi _).symm))
    apply remove
    apply (kept_step ρ S (applyGate o v)).trans
    exact Set.insert_subset ⟨_,hv i,Or.inl hl,hi.symm⟩ Set.Subset.rfl
  have hp (i) : ¬Flat ρ (v i) := fun h => hh ⟨i,h⟩
  have hu := gate_run (kept ρ S) o (fun i => v i ∘ ρ)
    (fun i => ⟨_,hv i,Or.inl (hp i),rfl⟩)
  have he : applyGate o (fun i => v i ∘ ρ) = applyGate o v ∘ ρ := by cases o <;> rfl
  rw [he] at hu
  exact ⟨1,hu.trans (discard_run (kept_step _ _ _)),
    Nat.add_le_add_left (card_le_card (prior hv hf hp _ _)) _⟩

end Drop

end QGCT.Gap.PairTests.Isolation.Guard
