module

public import QGCT.Gap.GuardXorInverter

/-!
# Exact fresh XOR cost near the binary minimum

Let K be the cheaper of the two old output polarities
and B the minimum binary count. If K ≤ B + 1, both
masked polarities cost exactly K + 4. In particular a
binary-optimal computation pays eight for two mask bits.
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

namespace Toggle

open BooleanSemantics
open QGCT.Gap.PairTests.Isolation.Xor (orient)

variable {p : Program signature (r+1) k} {a : BitString r} {w : Wire (r+1)}
  {c : Bool} {x y : Wire r} {ρ : BitString r → BitString n}



def cheaper (g : Wire r) := min (poolCost {g}) (poolCost {Bool.not ∘ g})

theorem baseline_empty (g : Wire r) : baseline g ∅ = cheaper g := by
  simp [baseline,cheaper]

theorem cheaper_neg (g : Wire r) : cheaper (Bool.not ∘ g) = cheaper g := by
  unfold cheaper
  rw [show Bool.not ∘ Bool.not ∘ g = g by funext x; simp,min_comm]

theorem cheaper_min (g : Wire r) : binarySize g ≤ cheaper g := by
  have hl := split_lower g
  have hr := split_lower (Bool.not ∘ g)
  rw [negated] at hr
  unfold cheaper
  omega

theorem mask_upper (hg : ¬Static g) : poolCost {balancedLift g} ≤ cheaper g + 4 := by
  simpa [Xor.pending,maskParity,baseline_empty] using upper hg ∅

theorem mask_lower (hg : ¬Static g) :
    min (cheaper g + 4) (binarySize g + 5) ≤ poolCost {balancedLift g} := by
  by_cases h : cheaper g + 4 ≤ poolCost {balancedLift g}
  · exact (min_le_left _ _).trans h
  refine (min_le_right _ _).trans ?_
  obtain ⟨p,hp⟩ := poolCost_spec ({balancedLift g} : Pool (r+1))
  have hx := hp (Set.mem_singleton _)
  have hn := Apex.two_inversions hg hx (by rw [baseline_empty]; omega)
  have hb := binary_le hx
  rw [show binarySize (balancedLift g) = binarySize g + 3 from Xor.binary hg 1] at hb
  have hc := p.cost_binaryCost_add_notCost.le.trans p.cost_nonconstantCost_le
  omega

theorem exact_one (hg : ¬Static g) (h : cheaper g ≤ binarySize g + 1) :
    poolCost {balancedLift g} = cheaper g + 4 := by
  have := mask_lower hg
  exact le_antisymm (mask_upper hg) (by omega)

theorem not_live (hg : ¬Static g) : ¬Static (Bool.not ∘ g) := by
  rw [show Bool.not ∘ g = orient true g by funext x; simp [orient]]
  exact Xor.oriented true hg

theorem opposite_mask (g : Wire r) : Bool.not ∘ balancedLift g = balancedLift (Bool.not ∘ g) := by
  funext x
  simp [balancedLift]

theorem both_signs (hg : ¬Static g) (h : cheaper g ≤ binarySize g + 1) :
    poolCost {balancedLift g} = cheaper g + 4 ∧
    poolCost {Bool.not ∘ balancedLift g} = cheaper g + 4 := by
  refine ⟨exact_one hg h,?_⟩
  rw [opposite_mask,exact_one (not_live hg) (by rwa [cheaper_neg,negated]),cheaper_neg]

theorem two_masks (hg : ¬Static g) (h : cheaper g = binarySize g) :
    poolCost {maskParity g 2} = cheaper g + 8 ∧
    poolCost {Bool.not ∘ maskParity g 2} = cheaper g + 8 := by
  obtain ⟨hl,hr⟩ := both_signs hg (by omega)
  have he : cheaper (balancedLift g) = cheaper g + 4 := by
    unfold cheaper at *
    rw [hl,hr,min_self]
  have hh := both_signs (Xor.live g) (by
    rw [he,show binarySize (balancedLift g) = binarySize g + 3 from Xor.binary hg 1]
    omega)
  rw [he] at hh
  exact hh

theorem two_masks_of_binary (hg : ¬Static g) (h : poolCost {g} = binarySize g) :
    poolCost {maskParity g 2} = poolCost {g} + 8 ∧
    poolCost {Bool.not ∘ maskParity g 2} = poolCost {g} + 8 := by
  have he : cheaper g = poolCost {g} :=
    le_antisymm (min_le_left _ _) (h ▸ cheaper_min g)
  simpa only [he] using two_masks hg (he.trans h)


end Toggle

end QGCT.Gap.PairTests.Isolation.Guard
