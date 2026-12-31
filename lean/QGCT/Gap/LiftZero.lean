module

public import QGCT.Gap.LiftDistortion

/-!
# The zero-cost class alone tests unrestricted polynomial distortion

Its members are exactly the monotone self-dual functions. One may
require that they have no inessential input coordinates. The factor
inequality still uses actual gate complexity and unrestricted prices.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open FourCube

variable {n : ℕ} {f : BooleanFunction n}

def first : BooleanFunction 1 := fun x => x 0

theorem uses_first : UsesEveryBit first := by
  intro i
  fin_cases i
  exact ⟨fun _ => false,by simp [first]⟩

theorem zero_iff : profileCost 2 {f} = 0 ↔ Monotone f ∧ SelfDual f := by
  constructor
  · intro he
    obtain ⟨U,ht,hs⟩ := profileCost_spec 2 {f}
    rw [he] at ht
    cases ht
    have hu := (dual_hull (dual_inputs n)).mp (hs rfl)
    refine ⟨?_,hu.1⟩
    intro x y h
    apply Bool.le_iff_imp.mpr
    apply hu.2
    rintro _ ⟨i,rfl⟩
    exact Bool.le_iff_imp.mp (h i)
  rintro ⟨hm,hd⟩
  have hh : f ∈ hull 2 (inputs n) :=
    (dual_hull (dual_inputs n)).mpr ⟨hd,fun _ _ h => Bool.le_iff_imp.mp (hm (h.le Set.Subset.rfl))⟩
  exact Nat.eq_zero_of_le_zero (profileCost_le Trace.start (Set.singleton_subset_iff.mpr hh))

theorem first_iff : Nonempty (Mutual first f) ↔ Monotone f ∧ SelfDual f := by
  constructor
  · rintro ⟨u⟩
    rw [← zero_iff,u.ordinary,zero_iff]
    exact ⟨fun _ _ h => h 0,fun _ => rfl⟩
  rintro ⟨hm,hd⟩
  let u : CubeMap 1 n :=
    ⟨fun x _ => f x,fun _ _ h _ => hm h,fun x => funext fun _ => hd x⟩
  let v : CubeMap n 1 :=
    ⟨fun x _ => x 0,fun _ _ h _ => h 0,fun _ => rfl⟩
  exact ⟨u,v,rfl,funext fun x => diagonal hm hd (x 0)⟩

theorem polynomial_zero :
    PolynomialDistortion ↔ Test (fun _ g => UsesEveryBit g ∧ profileCost 2 {g} = 0) := by
  simpa only [Test,member,first_iff,zero_iff] using polynomial_class uses_first

theorem polynomial_monotone_selfdual :
    PolynomialDistortion ↔ Test (fun _ g => UsesEveryBit g ∧ Monotone g ∧ SelfDual g) := by
  simpa only [Test,zero_iff] using polynomial_zero


end QGCT.Gap.Slices.Lift
