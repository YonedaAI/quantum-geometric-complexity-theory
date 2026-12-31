module

public import QGCT.Tomography.Even

/-!
# The odd truncated moment problem for two involutions

The larger of the two doubled ranks is the complete dimension
requirement. Agreement on shorter products makes the interpolating
states an actual orbit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Tomography

open QGCT.Rotor Matrix
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {I : Type*} {L d : ℕ} {m : Data I} {A : Experiment E} {x : I → E}

theorem lift_double {v : Index I L → E} (h : Mixed (base m L) (bridge m L) A v)
    (hc : Cancels m (2*L+1)) : Follows A v := by
  intro i w b hw
  let p : Index I L := (i,⟨w,hw.le⟩)
  let q : Index I L := (i,⟨b::w,hw⟩)
  have he := hc i i w.reverse w b (by rw [List.length_reverse]; omega)
  change pairVec A v b (true,p) = pairVec A v b (false,q)
  apply same
  · rw [doubled h]
    exact he.symm
  rw [doubled h]
  simp [double,base,bridge,q,p]

theorem odd [Fintype I] :
    Possible m (2*L+1) d ↔ Cancels m (2*L+1) ∧
      ∀ b, (double (base m L) (bridge m L b)).PosSemidef ∧
        (double (base m L) (bridge m L b)).rank ≤ d := by
  constructor
  · rintro ⟨A,x,h⟩
    exact ⟨h.cancels,two_tables.mp ⟨A,_,h.paired⟩⟩
  rintro ⟨hc,h⟩
  obtain ⟨A,v,hv⟩ := two_tables.mpr h
  have he := trajectory (lift_double hv hc)
  refine ⟨A,seeds v,read_double ?_⟩
  rwa [he]

def atOdd [Fintype I] (m : Data I) (L : ℕ) :=
  max (double (base m L) (bridge m L false)).rank (double (base m L) (bridge m L true)).rank

theorem least_odd [Fintype I] (h : Fits m (2*L+1) A (x := x)) :
    IsLeast {n | Possible m (2*L+1) n} (atOdd m L) := by
  constructor
  · apply odd.mpr
    refine ⟨h.cancels,fun b => ?_⟩
    refine ⟨?_,?_⟩
    · rw [← doubled h.paired]
      exact posSemidef_gram _ _
    cases b
    · exact le_max_left _ _
    exact le_max_right _ _
  intro n hn
  have he := (odd.mp hn).2
  exact max_le (he false).2 (he true).2

theorem least_even [Fintype I] (h : Fits m (2*L) A (x := x)) :
    IsLeast {n | Possible m (2*L) n} (base m L).rank := by
  refine ⟨even.mpr ⟨h.cancels,?_,le_rfl⟩,fun _ hn => (even.mp hn).2.2⟩
  rw [← h.base_eq le_rfl]
  exact posSemidef_gram _ _

end QGCT.Tomography
