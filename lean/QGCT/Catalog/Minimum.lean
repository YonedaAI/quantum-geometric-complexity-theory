module

public import QGCT.Catalog.Representatives

/-!
# A syntactically selected representative for every minimum request

An optimal program has one new Boolean function on every gate. Its labeled
presentations are therefore all distinct. The least optimal program code
covering a request passes both purely syntactic tests.
-/

@[expose] public section

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Reduced

theorem full_injective (p : Program signature m k)
    (hc : (available interpretation p).ncard = m + k) :
    Function.Injective (p.wireFunction interpretation) := by
  classical
  let f := p.wireFunction interpretation
  have hh : Fintype.card (Wire m k) = Fintype.card (Set.range f) := by
    rw [Wire.card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hc.symm
  have he := (Fintype.bijective_iff_surjective_and_card (Set.rangeFactorization f)).mpr
    ⟨Set.rangeFactorization_surjective,hh⟩
  exact fun _ _ h => he.1 (Subtype.ext h)

theorem optimal_irredundant (S : Pool m) (p : Program signature m (poolCost S))
    (h : S ⊆ available interpretation p) : p.Irredundant interpretation := by
  have hc : (available interpretation p).ncard = m + poolCost S := by
    apply le_antisymm (available_card_le p)
    rw [← available_cost]
    exact Nat.add_le_add_left ((optimalPrice m).mono h) _
  intro i j he
  apply Wire.gate.inj (inputCount := m)
  apply full_injective p hc
  rwa [Program.wireFunction_gate,Program.wireFunction_gate]

theorem rigid {u : Fin (count m k)}
    (h : ((programCode m k).symm u).Irredundant interpretation)
    (π σ : Equiv.Perm (Fin k)) (he : label m k u π = label m k u σ) : π = σ := by
  have hs : π.symm = σ.symm := Equiv.ext (fun i => h (functions_eq (label_eq he) i))
  simpa using congrArg Equiv.symm hs

theorem representative_exists (S : Pool m) :
    ∃ i, S ⊆ available interpretation (representative m (poolCost S) i) := by
  classical
  let k := poolCost S
  let A := Finset.univ.filter fun v => S ⊆ available interpretation ((programCode m k).symm v)
  have hn : A.Nonempty := by
    obtain ⟨p,hp⟩ := poolCost_spec S
    refine ⟨programCode m k p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [Equiv.symm_apply_apply]
    exact hp
  let u := A.min' hn
  have hu : S ⊆ available interpretation ((programCode m k).symm u) :=
    (Finset.mem_filter.mp (A.min'_mem hn)).2
  have hs : u ∈ selected m k := by
    apply mem_selected.mpr
    refine ⟨rigid (optimal_irredundant S _ hu),fun v π σ he => ?_⟩
    exact A.min'_le v (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hu.trans (subset_of_present_eq (label_eq he))⟩)
  let E := (selected m k).orderIsoOfFin rfl
  refine ⟨E.symm ⟨u,hs⟩,?_⟩
  change S ⊆ available interpretation ((programCode m k).symm (E (E.symm ⟨u,hs⟩)).val)
  rw [OrderIso.apply_symm_apply]
  exact hu

end Reduced

end QGCT.Catalog
