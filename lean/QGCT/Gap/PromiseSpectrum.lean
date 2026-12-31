module

public import QGCT.Gap.PromiseTests

/-!
# Gate spectra for partial truth tables

Completions may behave arbitrarily at rows with two or
more true terms. Every feasible triple of literal gate
counts is already attained by an ordinary disjunction
of the new terms with some completion of the old tests.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Promise

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

variable {T : Tests r} {U : Tests n} {p : Program signature n k}

variable {d b t : ℕ} {F : Wire (r+7*m)} {α β : ℝ}

def Cost (T : Tests r) (k b t : ℕ) := ∃ h, Passes T h ∧ GateCounts h k b t

theorem spectrum (h : Both T) (m k b t : ℕ) :
    Cost (expand T m) k b t ↔
      ∃ j d, k = j + 11*m ∧ b = d + 11*m ∧ Cost T j d t := by
  constructor
  · rintro ⟨F,hF,p,hp,rfl,rfl⟩
    obtain ⟨j,Q,u,hQ,hu,hk,hb,ht⟩ := inverse h hF hp
    refine ⟨k-11*m,p.cost bcost-11*m,by omega,by omega,u,hu,?_⟩
    apply (GateCounts.iff_resources (hu.nonstatic h) _ _ _).mpr
    have hc := p.cost_binaryCost_add_notCost.le.trans p.cost_nonconstantCost_le
    exact ⟨⟨_,Q,Set.singleton_subset_iff.mpr hQ,by omega,by omega,ht⟩,by omega⟩
  rintro ⟨j,d,rfl,rfl,u,hu,hc⟩
  exact ⟨chain u m,hu.chain m,(chain_counts (hu.nonstatic h) m j d t).mpr hc⟩

theorem dominates (hg : ¬ Static g) (hF : Passes (expand (full g) m) F)
    (hc : GateCounts F k b t) : GateCounts (chain g m) k b t := by
  obtain ⟨j,d,rfl,rfl,u,hu,hc⟩ :=
    (spectrum (both_full hg) m k b t).mp ⟨F,hF,hc⟩
  exact (chain_counts hg m j d t).mpr (full_eq hu ▸ hc)

theorem completion_recover (hg : ¬ Static g) {p : Program signature (r+7*m) k}
    (hF : Passes (expand (full g) m) F) (hp : F ∈ available interpretation p) :
    ∃ j, ∃ Q : Program signature r j, g ∈ available interpretation Q ∧
      j + 11*m ≤ k ∧ Q.cost bcost + 11*m ≤ p.cost bcost ∧ Q.cost notCost ≤ p.cost notCost := by
  obtain ⟨j,Q,u,hQ,hu,hc⟩ := inverse (both_full hg) hF hp
  exact ⟨j,Q,full_eq hu ▸ hQ,hc⟩

theorem completion_pool (hg : ¬ Static g) (hF : Passes (expand (full g) m) F) :
    poolCost {g} + 11*m ≤ poolCost {F} := by
  obtain ⟨p,hp⟩ := poolCost_spec ({F} : Pool (r+7*m))
  obtain ⟨j,Q,hQ,hj,_,_⟩ := completion_recover hg hF (hp (Set.mem_singleton _))
  exact (Nat.add_le_add_right (poolCost_le Q (Set.singleton_subset_iff.mpr hQ)) _).trans hj

theorem completion_complexity (hg : ¬ Static g) (hF : Passes (expand (full g) m) F) :
    complexity interpretation (Cslib.Circuits.single g) + 11*m ≤
      complexity interpretation (Cslib.Circuits.single F) := by
  rw [← optimalPrice_singleton,← optimalPrice_singleton]
  exact completion_pool hg hF

theorem completion_binary (hg : ¬ Static g) (hF : Passes (expand (full g) m) F) :
    binarySize g + 11*m ≤ binarySize F := by
  obtain ⟨k,p,hp,hb⟩ := optimum F
  obtain ⟨j,Q,hQ,_,hc,_⟩ := completion_recover hg hF hp
  exact (Nat.add_le_add_right (binary_le hQ) _).trans (hc.trans hb.le)

theorem completion_weighted (ha : 0 ≤ α) (hb : 0 ≤ β) (hg : ¬ Static g)
    (hF : Passes (expand (full g) m) F) :
    weighted α β g + (11:ℝ)*m*α ≤ weighted α β F := by
  rw [← chain_weighted_all ha hb hg]
  apply le_weighted
  intro k p hp
  obtain ⟨q,hq,hc,hd⟩ := dominates hg hF (show GateCounts F k (p.cost bcost) (p.cost notCost)
    from ⟨p,hp,rfl,rfl⟩)
  have hh := weighted_le ha hb hq
  rwa [amount,hc,hd] at hh

theorem completion_least (hg : ¬ Static g) (m : ℕ) :
    IsLeast {c | ∃ f, Passes (expand (full g) m) f ∧ poolCost {f} = c}
      (poolCost {g} + 11*m) := by
  refine ⟨⟨chain g m,(passes_full g).chain m,chain_pool hg m⟩,?_⟩
  rintro c ⟨f,hf,rfl⟩
  exact completion_pool hg hf

end QGCT.Gap.PairTests.Isolation.Promise
