module

public import QGCT.Masking.NoiseCubic
public import QGCT.Masking.PositionCircuit
public import QGCT.Masking.Convolution

/-!
# A quadratic gate bound for the unmarked cubic graph

Compute the square and cube in a power basis and compare with the
second word. The final gate tests the leading tag.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Moments
open Cslib.Circuits.Boolean (interpretation)

namespace Noise

variable {m : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] (b : BinaryBasis m K)

def graphCost (m : ℕ) := 30*m^2 + 12*m + 2

theorem marked_cost (hb : IsPower b) : size (marked b (fun _ => false)) ≤ graphCost m := by
  let n := m + m + 1
  let y (x : BitString n) := encode b (front m m (rest x))
  have hy : wires b y ⊆ inputs n := by
    rintro _ ⟨i,rfl⟩
    refine ⟨(Fin.castAdd m i).succ,?_⟩
    funext x
    simp only [y,coord_encode]
    rfl
  let u (x : BitString n) := y x * y x * y x
  have h₁ := synthesis_product b hb hy hy
  have h₂ : Synthesis interpretation (inputs n) (wires b u)
      (productCost m + productCost m) :=
    h₁.trans (synthesis_product b hb Set.subset_union_right
      (hy.trans Set.subset_union_left))
  let S := inputs n ∪ wires b u
  have hu (i : Fin m) : (fun x => cube b (front m m (rest x)) i) ∈ S := by
    refine Set.mem_union_right _ ⟨i,?_⟩
    funext x
    have hh := coord_encode b i ((encode b).symm (u x))
    rw [Equiv.apply_symm_apply] at hh
    simpa only [cube,pow_succ,pow_zero,one_mul,y,u] using hh
  have hv (i : Fin m) : (fun x => back m m (rest x) i) ∈ S :=
    Set.mem_union_left _ ⟨(Fin.natAdd m i).succ,rfl⟩
  have ht : (fun x : BitString n => x 0) ∈ S := Set.mem_union_left _ ⟨0,rfl⟩
  have hc := h₂.trans ((Positions.synthesis_eq_word _ _ hu hv).and (Synthesis.of_mem ht))
  have he : productCost m + productCost m + (m*6+1+0+1) = graphCost m := by
    unfold graphCost productCost
    ring
  have eq : marked b (fun _ => false) = (fun x => graph b (rest x) && x 0) := by
    funext x
    simp [marked,tag]
  rw [← he,eq]
  exact hc.complexity_le

theorem many_marked (hb : IsPower b) :
    ∃ g : BooleanFunction (m+m+1), size g ≤ graphCost m ∧
      2^(2^m) ≤ {f : BooleanFunction (m+m+1) | ∀ d,
        TVClose f g d ((2*(d:ℝ)*↑(d-1 : ℕ))/2^(m+m+1))}.ncard := by
  refine ⟨marked b (fun _ => false),marked_cost b hb,?_⟩
  have hc : (Set.range (marked b)).ncard = 2^(2^m) := by
    rw [Set.ncard_range_of_injective (marked_injective b)]
    simp [Nat.card_eq_fintype_card,BooleanFunction,BitString]
  rw [← hc]
  apply Set.ncard_mono
  rintro _ ⟨h,rfl⟩ d
  exact (graph_thin b).tv _ _ d

end Noise

end QGCT.Masking
