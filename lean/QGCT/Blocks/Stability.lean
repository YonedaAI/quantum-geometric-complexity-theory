module

public import QGCT.Blocks.Finite

/-!
# Eventual exactness of finite word ranks

The scalar approximations converge, but convergence alone does not
preserve rank. The ordered grid and positivity give exact stability.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical
open QGCT.Spectral QGCT.Comparison

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform

open QGCT.Torsion Module

namespace QGCT.Blocks

def measured (s : Bool) (i M L : ℕ) := size (clocks (approx (stream s i) M)) L

variable (s : Bool) {i : ℕ} {A : Set Word} (hi : Decides i A)
include hi

theorem hit {d : ℕ} :
    (∀ᶠ M in atTop, d < highest (stream s i) M) ↔ d ∈ band s i := by
  simp only [← meets_iff,Meets,← free_at s i _ d (ZMod 2) 2]
  exact stable_free _ _ _ hi

theorem ceiling {d : ℕ} (h : d ∉ band s i) (M : ℕ) :
    highest (stream s i) M ≤ d := by
  by_contra! hh
  obtain ⟨j,_,hj⟩ := (meets_iff _ _ d).mpr hh
  exact h (hi.initial (Set.mem_range_self (word j)) hj)

theorem exact_ceiling {d : ℕ} (h : d ∉ band s i) (h' : ∀ j < d, j ∈ band s i) :
    ∀ᶠ M in atTop, highest (stream s i) M = d := by
  have hd : d ≠ 0 := fun e => h (e ▸ zero_mem _ _)
  filter_upwards [(hit s hi).mpr (h' (d-1) (by omega))] with M hm
  exact le_antisymm (ceiling s hi h M) (by omega)

theorem sup_bound (M L : ℕ) : measured s i M L ≤ dimensionAt s i L := by
  rw [measured,finite_dimension]
  by_cases he : Easy s A
  · obtain ⟨d,hd,_,he⟩ := stops s hi he
    rw [he]
    have := ceiling s hi hd M
    omega
  rw [(growth_iff s hi).mpr he]
  exact min_le_left _ _

theorem stable (L : ℕ) : ∀ᶠ M in atTop, measured s i M L = dimensionAt s i L := by
  by_cases he : Easy s A
  · obtain ⟨d,hd,h',he⟩ := stops s hi he
    filter_upwards [exact_ceiling s hi hd h'] with M hm
    rw [measured,finite_dimension,hm,he]
  filter_upwards [(hit s hi).mpr (hi.full he L)] with M hm
  rw [measured,finite_dimension,(growth_iff s hi).mpr he,min_eq_left (by omega)]

theorem maximum (L : ℕ) :
    IsGreatest (Set.range (fun M => measured s i M L)) (dimensionAt s i L) := by
  refine ⟨(stable s hi L).exists,?_⟩
  rintro _ ⟨M,rfl⟩
  exact sup_bound s hi M L

end QGCT.Blocks
