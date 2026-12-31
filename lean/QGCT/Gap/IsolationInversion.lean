module

public import QGCT.Gap.IsolationTransfer
public import QGCT.Gap.CutFactorial
public import CslibFrontier.Computability.Circuit.Boolean.Inversion.Markov

/-!
# Exact transfer for circuits attaining both resource minima

The decrease from Markov's inversion theorem is unchanged
by these joins. If a ground circuit attains both the least
binary count and the least negation count with no constants,
all its iterated disjunctions do as well. The decrease and
Markov results are from Samuel Schlesinger's CSLib Frontier
formalization.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r}
local notation "oneWire" => Cslib.Circuits.single
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

theorem compare_decrease (u : BitString n → BitString r) (hu : Monotone u)
    (h : ∀ s t, s ≤ t → g (u s) ≤ g (u t) → f s ≤ f t) :
    decrease (oneWire f) ≤ decrease (oneWire g) := by
  let R := decreaseTo (oneWire g)
  have hr := isDescentRank_decreaseTo (oneWire g)
  refine decrease_le_of_descentRank (rank:=R ∘ u) ⟨?_,?_⟩ (fun s => decreaseTo_le_decrease _ _)
  · exact fun _ _ h => hr.monotone (hu h)
  intro s t hs he i
  exact h s t hs (hr.preserves_eq (hu hs) he 0)

theorem joined_decrease (e : Vertex ⊕ Fin r ≃ Fin n) (g : Wire r) :
    decrease (oneWire (joined e g)) = decrease (oneWire g) := by
  apply le_antisymm
  · refine compare_decrease (right e) (fun _ _ h i => h _) ?_
    intro s t h hh
    have hl : left e s ≤ left e t := fun i => h _
    have hv := Slices.Cut.seven_monotone hl
    exact (by decide : ∀ x y z t : Bool, x ≤ z → y ≤ t → (x || y) ≤ (z || t)) _ _ _ _ hv hh
  refine compare_decrease (install e (ground 7)) ?_ ?_
  · intro s t h i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl j => simp
    | inr j => simpa using h j
  intro s t _ h
  simpa [show seven (ground 7) = false by decide] using h

theorem chain_decrease (g : Wire r) (m : ℕ) :
    decrease (oneWire (chain g m)) = decrease (oneWire g) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [chain,joined_decrease,ih]

def minimumNot (f : Wire n) := Nat.clog 2 (decrease (oneWire f) + 1)

theorem threshold (f : Wire n) (k : ℕ) :
    (∃ c : Circuit signature n 1, c.Computes interpretation (oneWire f) ∧
      c.program.cost notCost ≤ k) ↔ minimumNot f ≤ k := by
  rw [minimumNot,exists_computes_notCost_le_iff,Nat.clog_le_iff_le_pow (by decide)]
  exact Iff.rfl

theorem chain_inversion (g : Wire r) (m : ℕ) :
    minimumNot (chain g m) = minimumNot g := by
  rw [minimumNot,chain_decrease,minimumNot]

theorem lower_not {p : Program signature n k} (hp : f ∈ available interpretation p) :
    minimumNot f ≤ p.cost notCost := by
  obtain ⟨w,hw⟩ := hp
  exact (threshold _ _).mp ⟨⟨p,fun _ => w⟩,fun s => funext fun _ => congrFun hw s,le_rfl⟩

theorem split_lower (f : Wire n) : binarySize f + minimumNot f ≤ poolCost {f} := by
  obtain ⟨p,hp⟩ := poolCost_spec ({f} : Pool n)
  have hb := binary_le (hp (Set.mem_singleton _))
  have ht := lower_not (hp (Set.mem_singleton _))
  exact (Nat.add_le_add hb ht).trans
    (p.cost_binaryCost_add_notCost.le.trans p.cost_nonconstantCost_le)

theorem chain_minima (hg : ¬ Static g) (m : ℕ) :
    binarySize g + minimumNot g + 11*m ≤ poolCost {chain g m} := by
  have h := split_lower (chain g m)
  rw [chain_exact hg,chain_inversion] at h
  omega

theorem chain_optimal (hg : ¬ Static g) (he : poolCost {g} = binarySize g + minimumNot g)
    (m : ℕ) : poolCost {chain g m} = poolCost {g} + 11*m := by
  refine le_antisymm (chain_size hg m).2 ?_
  rw [he]
  exact chain_minima hg m

theorem optimal_resources (hg : ¬ Static g) (he : poolCost {g} = binarySize g + minimumNot g)
    {p : Program signature (r+7*m) k} (hp : chain g m ∈ available interpretation p)
    (hk : k ≤ poolCost {chain g m}) :
    p.cost bcost = binarySize g + 11*m ∧ p.cost notCost = minimumNot g ∧
    p.cost bcost + p.cost notCost = k := by
  have hb := binary_le hp
  have ht := lower_not hp
  rw [chain_exact hg] at hb
  rw [chain_inversion] at ht
  rw [chain_optimal hg he,he] at hk
  have hc := p.cost_binaryCost_add_notCost.le.trans p.cost_nonconstantCost_le
  omega

end QGCT.Gap.PairTests.Isolation
