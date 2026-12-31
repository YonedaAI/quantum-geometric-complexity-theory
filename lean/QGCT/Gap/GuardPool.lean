module

public import QGCT.Gap.GuardSpectrum

/-!
# The resulting ordinary multi-output circuit problem

Attach the OR chain to one distinguished output while
retaining all the other outputs on every row. A joint
lower bound needs their values only on negative tests.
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


variable {p : Program signature r k}

def attach (g : Wire r) (U : Pool r) (m : ℕ) : Pool (r+7*m) :=
  insert (chain g m) (along U m)

theorem Solves.of_subset (hs : Passes T g) (hp : insert g U ⊆ available interpretation p) :
    Solves T U p :=
  ⟨⟨g,hp (Set.mem_insert _ _),hs⟩,
    fun w hw => ⟨w,hp (Set.mem_insert_of_mem _ hw),Set.eqOn_refl _ _⟩⟩

theorem attach_inverse (hg : ¬Static g) (hu : Active (full g) U)
    {p : Program signature (r+7*m) k} (hp : attach g U m ⊆ available interpretation p) :
    ∃ j, ∃ Q : Program signature r j, Solves (full g) U Q ∧
      j + 11*m ≤ k ∧ Q.cost bcost + 11*m ≤ p.cost bcost ∧ Q.cost notCost ≤ p.cost notCost :=
  inverse (both_full hg) hu (Solves.of_subset ((passes_full g).chain m) hp)

theorem attach_forward (m : ℕ) (hp : insert g U ⊆ available interpretation p) :
    ∃ q : Program signature (r+7*m) (k+11*m), attach g U m ⊆ available interpretation q ∧
      q.cost bcost = p.cost bcost + 11*m ∧ q.cost notCost = p.cost notCost := by
  obtain ⟨q,hq,hq',hc⟩ := advance m (hp (Set.mem_insert _ _))
  exact ⟨q,Set.insert_subset hq ((along_mono ((Set.subset_insert _ _).trans hp) m).trans hq'),hc⟩

theorem attach_upper (g : Wire r) (U : Pool r) (m : ℕ) :
    poolCost (attach g U m) ≤ poolCost (insert g U) + 11*m := by
  obtain ⟨p,hp⟩ := poolCost_spec (insert g U)
  obtain ⟨q,hq,_⟩ := attach_forward m hp
  exact poolCost_le q hq

theorem attach_step (g : Wire r) (U : Pool r) (m : ℕ) :
    attach g U (m+1) = insert (joined (next (r+7*m)) (chain g m))
      (extend (next (r+7*m)) (along U m)) := by
  rw [attach,chain,along]

theorem successor_upper (g : Wire r) (U : Pool r) (m : ℕ) :
    poolCost (attach g U (m+1)) ≤ poolCost (attach g U m) + 11 := by
  obtain ⟨p,hp⟩ := poolCost_spec (attach g U m)
  have hp : insert (chain g m) (along U m) ⊆ available interpretation p := hp
  obtain ⟨q,hq,hq',_⟩ := grow (next (r+7*m)) (hp (Set.mem_insert _ _))
  rw [attach_step]
  exact poolCost_le q
    (Set.insert_subset hq ((Set.image_mono ((Set.subset_insert _ _).trans hp)).trans hq'))

theorem linear_tail (hg : ¬Static g) (U : Pool r) :
    ∃ a d, d ≤ poolCost (insert g U) ∧
      ∀ m, a ≤ m → poolCost (attach g U m) = d + 11*m := by
  have lower (m) : 11*m ≤ poolCost (attach g U m) := by
    obtain ⟨p,hp⟩ := poolCost_spec (attach g U m)
    obtain ⟨j,q,_,hk,_⟩ := chain_recover_joint hg (hp (Set.mem_insert _ _))
    omega
  let s (m) := poolCost (attach g U m) - 11*m
  have hs : Antitone s := by
    apply antitone_nat_of_succ_le
    intro m
    unfold s
    have := successor_upper g U m
    omega
  have hex : ∃ d, ∃ m, s m = d := ⟨s 0,0,rfl⟩
  obtain ⟨a,ha⟩ := Nat.find_spec hex
  refine ⟨a,s a,?_,?_⟩
  · unfold s
    have := attach_upper g U a
    omega
  intro m hm
  have hc : s a ≤ s m := by rw [ha]; exact Nat.find_min' hex ⟨m,rfl⟩
  have hd := hs hm
  unfold s at hc hd ⊢
  have := lower m
  omega

end QGCT.Gap.PairTests.Isolation.Guard
