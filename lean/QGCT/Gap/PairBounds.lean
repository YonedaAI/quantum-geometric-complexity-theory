module

public import QGCT.Gap.PairStable
public import QGCT.Gap.PairTrade

/-!
# The unrestricted window for a disjunction of blocks

Any improvement on the positive upper bound needs a
negation. Independently, protected dependence forces at
least ten binary gates per block, less one. These bounds
match for one block.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {p : Program signature (m*7) k}

theorem signed_net (hm : 0 < m) (hf : target m ∈ available interpretation p) :
    ∃ P : Scheme (n:=m*7) (fun _ => False),
      P.Used (target m) ∧ P.gates.card ≤ p.cost binaryCost ∧
      20*m + (∑ x ∈ P.all, P.overload x) ≤ 2*(P.gates.card+1) := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hr := combined_reads (layout m)
  have hs : Function.Surjective (layout m) := finProdFinEquiv.surjective
  obtain ⟨P,ht,hc,hb⟩ := unrestricted_net hf (combined_zero _) (hr.all hs)
    (hr.nonbase hs) hr.nonzero (chosen_stable m)
  rw [chosen_card] at hb
  exact ⟨P,ht,hc,by omega⟩

theorem binary_lower (hm : 0 < m) (hf : target m ∈ available interpretation p) :
    10*m ≤ p.cost binaryCost + 1 := by
  obtain ⟨_,_,hc,hb⟩ := signed_net hm hf
  omega

theorem paid_lower (hm : 0 < m) (hf : target m ∈ available interpretation p) :
    10*m + p.cost notCost ≤ k + 1 := by
  have h := binary_lower hm hf
  rw [show binaryCost = Cslib.Circuits.Boolean.binaryCost by funext o; cases o <;> rfl] at h
  have hs := p.cost_binaryCost_add_notCost
  have hn := p.cost_nonconstantCost_le
  omega

theorem program_window (hm : 0 < m) (hf : target m ∈ available interpretation p) :
    10*m ≤ k := by
  by_cases hn : p.cost notCost = 0
  · have hh := positive_lower hm hf hn
    have hc := binary_upper p
    omega
  have h := paid_lower hm hf
  omega

theorem ordinary_lower (hm : 0 < m) :
    10*m ≤ complexity interpretation (Cslib.Circuits.single (target m)) := by
  apply le_complexity_iff.mpr
  intro C hC
  exact program_window hm (p:=C.program) ⟨C.outputs 0,funext fun x => congrFun (hC x) 0⟩

theorem ordinary_window (hm : 0 < m) :
    10*m ≤ complexity interpretation (Cslib.Circuits.single (target m)) ∧
    complexity interpretation (Cslib.Circuits.single (target m)) ≤ 11*m-1 ∧
    IsLeast (positiveCosts (target m)) (11*m-1) ∧
    (∀ N, batchCost {target m} N + m*(N/2) ≤ N*(11*m-1)) ∧
    maximumPrice {target m} ≤ (21*(m:ℝ)-2)/2 :=
  ⟨ordinary_lower hm,target_upper hm,positive_exact hm,target_batch hm,target_price hm⟩

theorem cheap_shape (hm : 0 < m) (hf : target m ∈ available interpretation p)
    (he : 2*k ≤ batchCost {target m} 2) :
    0 < p.cost notCost ∧ 2*p.cost notCost ≤ m ∧
    (∃ K, Packing (layout m) (negatives p) K ∧ m + 2*p.cost notCost ≤ 16*K.card) ∧
    (∃ P : Scheme (n:=m*7) (fun _ => False),
      P.Used (target m) ∧ P.gates.card ≤ p.cost binaryCost ∧
      2*p.cost notCost + (∑ x ∈ P.all, P.overload x) ≤ m) := by
  have hu := target_batch hm 2
  have hv := paid_lower hm hf
  refine ⟨?_,by omega,matching_batch hm hf he,?_⟩
  · by_contra! hn
    have hh := positive_lower hm hf (Nat.eq_zero_of_le_zero hn)
    have hc := binary_upper p
    omega
  obtain ⟨P,ht,hc,hb⟩ := signed_net hm hf
  have hs : p.cost binaryCost + p.cost notCost ≤ k := by
    rw [show binaryCost = Cslib.Circuits.Boolean.binaryCost by funext o; cases o <;> rfl,
      Program.cost_binaryCost_add_notCost]
    exact p.cost_nonconstantCost_le
  exact ⟨P,ht,hc,by omega⟩

end QGCT.Gap.PairTests
