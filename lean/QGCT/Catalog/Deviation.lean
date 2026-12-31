module

public import QGCT.Catalog.CrossIntervals
public import QGCT.Catalog.Helpers
public import QGCT.LinearRank.Gates
import Mathlib.Tactic.Linarith

/-!
# Universal saturation controls every price

For a real submodular price, subtract the gate budget times the number
of requested noninputs. This difference is submodular and decreases
while fresh internal gates are adjoined. Two available supersets meeting
exactly at the requested pool give a matching upper bound in terms of
the one deficit at the universe.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Cross

open QGCT.LinearRank (Rank GateBound)
open Sparse (outputs outputs_inputs outputs_fresh outputs_singleton)

variable {A B S T : Pool m} {p : Rank (BooleanFunction m)} {b : ℝ}

def error (p : Rank (BooleanFunction m)) (b : ℝ) (S : Pool m) :=
  p.value S - (outputs S : ℝ) * b

theorem outputs_modular (S T : Pool m) :
    outputs (S ∪ T) + outputs (S ∩ T) = outputs S + outputs T := by
  have hu : (S ∪ T) \ inputs m = (S \ inputs m) ∪ (T \ inputs m) := by
    ext f
    simp only [Set.mem_sdiff,Set.mem_union]
    tauto
  have hi : (S ∩ T) \ inputs m = (S \ inputs m) ∩ (T \ inputs m) := by
    ext f
    simp only [Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  unfold outputs
  rw [hu,hi,Set.ncard_union_add_ncard_inter]

theorem error_square (p : Rank (BooleanFunction m)) (b : ℝ) (S T : Pool m) :
    error p b (S ∪ T) + error p b (S ∩ T) ≤ error p b S + error p b T := by
  have hm : (outputs (S ∪ T) : ℝ) + outputs (S ∩ T) = (outputs S : ℝ) + outputs T :=
    by exact_mod_cast outputs_modular S T
  unfold error
  linarith only [p.square S T,congrArg (fun x => x*b) hm]

theorem error_inputs (hf : p.value (inputs m) = 0) (b : ℝ) (S : Pool m) :
    error p b (S ∪ inputs m) = error p b S := by
  have hu := p.subadd S (inputs m)
  rw [hf,add_zero] at hu
  rw [error,error,outputs_inputs,le_antisymm hu (p.mono Set.subset_union_left)]

theorem error_extend (g : GateBound p b) (hi : inputs m ⊆ S)
    (ht : Internal T) (hst : S ⊆ T) : error p b T ≤ error p b S := by
  let D := {A : Pool m | S ⊆ A ∧ A ⊆ T ∧ error p b A ≤ error p b S}
  have hn : D.Nonempty := ⟨S,Set.Subset.rfl,hst,le_rfl⟩
  obtain ⟨A,⟨ha,hb,hc⟩,hmax⟩ := D.toFinite.exists_maximal hn
  have hclosed : ClosedInside T A := by
    refine ⟨hi.trans ha,?_⟩
    rintro _ hu ⟨o,v,hv,rfl⟩
    by_cases hm : applyGate o v ∈ A
    · exact hm
    have hx : insert (applyGate o v) A ∈ D := by
      refine ⟨ha.trans (Set.subset_insert _ _),Set.insert_subset hu hb,le_trans ?_ hc⟩
      rw [error,error,outputs_fresh hm (hi.trans ha),Nat.cast_add,Nat.cast_one]
      have hg : p.value (insert (applyGate o v) A) ≤ p.value A + b := g.step A o v hv
      linarith only [hg]
    exact hmax hx (Set.subset_insert _ _) (Set.mem_insert _ _)
  rwa [Set.Subset.antisymm hb (ht.2 A hclosed)] at hc

theorem error_full (g : GateBound p b) (hf : p.value (inputs m) = 0)
    (ht : Internal T) : error p b T ≤ 0 := by
  have he := error_extend g Set.Subset.rfl ht ht.1
  simpa [error,hf,outputs] using he

theorem universal (m : ℕ) : Internal (Set.univ : Pool m) :=
  (internal_iff _).mpr (by rw [universe_cost,Set.ncard_univ,function_count])

theorem error_minimum (g : GateBound p b) (hf : p.value (inputs m) = 0) (S : Pool m) :
    error p b Set.univ ≤ error p b S := by
  rw [← error_inputs hf b S]
  exact error_extend g Set.subset_union_right (universal m) (Set.subset_univ _)

/-- The full deviation on any pool is bounded by the deficit at the
universe, for arbitrary real gate budget and price. -/
theorem stability (hm : 3 ≤ m) (g : GateBound p b) (hf : p.value (inputs m) = 0)
    (S : Pool m) : |error p b S| ≤ -error p b Set.univ := by
  obtain ⟨A,B,ha,hb,hab⟩ := independent hm
  have hu := error_full g hf (ha (S ∪ A) Set.subset_union_right)
  have hv := error_full g hf (hb (S ∪ B) Set.subset_union_right)
  have hs := error_square p b (S ∪ A) (S ∪ B)
  rw [← Set.union_inter_distrib_left,hab,error_inputs hf] at hs
  have ht := error_minimum g hf ((S ∪ A) ∪ (S ∪ B))
  exact abs_le.mpr ⟨by simpa using error_minimum g hf S,by linarith only [hu,hv,hs,ht]⟩

/-- Express the same result with only the original rank and gate price. -/
theorem uniform_bound (hm : 3 ≤ m) (g : GateBound p b) (hf : p.value (inputs m) = 0)
    (S : Pool m) : |p.value S - (outputs S : ℝ)*b| ≤
      (poolCost (Set.univ : Pool m) : ℝ)*b - p.value Set.univ := by
  have he : outputs (Set.univ : Pool m) = poolCost (Set.univ : Pool m) := by
    have hh := Sparse.add_helpers (Set.univ : Pool m)
    rwa [Sparse.internal_helpers (universal m),Nat.add_zero] at hh
  have hs := stability hm g hf S
  rwa [error,error,he,neg_sub] at hs

theorem rigidity (hm : 3 ≤ m) (g : GateBound p b) (hf : p.value (inputs m) = 0)
    (hu : p.value Set.univ = (poolCost (Set.univ : Pool m) : ℝ)*b) (S : Pool m) :
    p.value S = (outputs S : ℝ)*b := by
  have he := uniform_bound hm g hf S
  rw [hu,sub_self,abs_nonpos_iff] at he
  exact sub_eq_zero.mp he

end Cross

end QGCT.Catalog
