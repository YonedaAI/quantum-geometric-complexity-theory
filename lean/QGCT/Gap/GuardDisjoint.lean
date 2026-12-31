module

public import QGCT.Gap.GuardStatic

/-!
# Sharp direct sums for every finite Boolean pool

One new address bit plus each seven-bit term occupies
fresh coordinates. The shared DAG cost goes up by exactly
eleven per term, even with all old output lines retained.
The result also gives the full simultaneous budget region.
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


theorem keep {p : Program signature r k} {q : Program signature r m}
    (h : Both T) (hu : Active T U) (hp : Solves T U p)
    (hq : ∀ w ∈ available interpretation p, ¬Static w → w ∈ available interpretation q) :
    Solves T U q := by
  obtain ⟨f,hf,hs⟩ := hp.main
  refine ⟨⟨f,hq f hf (hs.nonstatic h),hs⟩,?_⟩
  intro w hw
  obtain ⟨y,hy,hy'⟩ := hp.aux w hw
  exact ⟨y,hq y hy ((hu _ hw).of_eq Set.Subset.rfl hy').nonstatic,hy'⟩

/-- Nonconstant side outputs are specified only on the negative
rows. The requested constants must be actual constant wires. -/
structure Checks (U : Pool r) (m : ℕ) (q : Program signature (r+1+7*m) k) : Prop where
  tests : Solves (expand (full (address r)) m) (along (copies (varying U)) m) q
  constants : colors U ⊆ colors (available interpretation q)

theorem along_constant {b : Bool} (h : (fun _ => b) ∈ U) (m : ℕ) :
    (fun _ => b) ∈ along U m := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [along]
    exact ⟨_,ih,rfl⟩

theorem checks_of_disjoint {q : Program signature (r+1+7*m) k}
    (hq : disjoint U m ⊆ available interpretation q) : Checks U m q := by
  constructor
  · refine Solves.of_subset ((passes_full (address r)).chain m) ?_
    apply Set.Subset.trans _ hq
    have hv : varying U ⊆ U := fun _ h => h.1
    have hh : copies (varying U) ⊆ copies U := Set.image_mono hv
    exact Set.insert_subset (Set.mem_insert _ _) ((along_mono hh m).trans (Set.subset_insert _ _))
  intro b hb
  exact mem_colors.mpr (hq (Set.mem_insert_of_mem _
    (along_constant (U:=copies U) ⟨_,mem_colors.mp hb,rfl⟩ _)))

theorem Checks.recover {q : Program signature (r+1+7*m) k} (hq : Checks U m q) :
    ∃ j, ∃ p : Program signature r j, U ⊆ available interpretation p ∧
      j + 11*m ≤ k ∧ p.cost bcost + 11*m ≤ q.cost bcost ∧ p.cost notCost ≤ q.cost notCost := by
  obtain ⟨v,t,ht,hb,hn,hk⟩ := reserve q
  have hh := keep ((both_full (address_live r)).expand m)
    ((exposed_active (address_exposed r) (moving U)).many m) hq.tests ht
  obtain ⟨l,s,hs,hk',hb',hn'⟩ := disjoint_tests (moving U) hh
  obtain ⟨p,hp,hb'',hn''⟩ := reinstate hs
  have := card_le_card hq.constants
  exact ⟨_,p,hp,by omega,by omega,by omega⟩

theorem disjoint_inverse {q : Program signature (r+1+7*m) k}
    (hq : disjoint U m ⊆ available interpretation q) :
    ∃ j, ∃ p : Program signature r j, U ⊆ available interpretation p ∧
      j + 11*m ≤ k ∧ p.cost bcost + 11*m ≤ q.cost bcost ∧ p.cost notCost ≤ q.cost notCost :=
  (checks_of_disjoint hq).recover

theorem disjoint_resources (U : Pool r) (m k b t : ℕ) :
    Resources (disjoint U m) (k+11*m) (b+11*m) t ↔ Resources U k b t := by
  constructor
  · rintro ⟨j,q,hq,hk,hb,ht⟩
    obtain ⟨l,p,hp,hk',hb',ht'⟩ := disjoint_inverse hq
    exact ⟨l,p,hp,by omega,by omega,ht'.trans ht⟩
  rintro ⟨j,p,hp,hk,hb,ht⟩
  obtain ⟨q,hq,hb',ht'⟩ := disjoint_forward m hp
  exact ⟨_,q,hq,by omega,by omega,ht'.le.trans ht⟩

theorem disjoint_exact (U : Pool r) (m : ℕ) :
    poolCost (disjoint U m) = poolCost U + 11*m := by
  apply le_antisymm
  · obtain ⟨p,hp⟩ := poolCost_spec U
    obtain ⟨q,hq,_⟩ := disjoint_forward m hp
    exact poolCost_le q hq
  obtain ⟨q,hq⟩ := poolCost_spec (disjoint U m)
  obtain ⟨j,p,hp,hk,_⟩ := disjoint_inverse hq
  exact (Nat.add_le_add_right (poolCost_le p hp) _).trans hk

theorem checks_optimal {q : Program signature (r+1+7*m) k} (hq : Checks U m q) :
    poolCost (disjoint U m) ≤ k := by
  rw [disjoint_exact]
  obtain ⟨j,p,hp,hk,_⟩ := hq.recover
  exact (Nat.add_le_add_right (poolCost_le p hp) _).trans hk

end QGCT.Gap.PairTests.Isolation.Guard
