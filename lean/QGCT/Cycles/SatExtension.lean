module

public import QGCT.Cycles.SatDegreeGrid

/-!
# The marker restriction has a polynomial extension but forces a degree gap

Every lower-degree candidate fails with positive lower density on the
marked lengths. The witness extension is constant on every length slice.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Degree

open Cslib.Complexity.UniformDiagonalization
open _root_.Turing Turing.MultiTapeTM.Universal

variable {d m : ℕ} {A B D : Description}

open Filter

variable (P : Mark A B)

def restriction (D : Description) (m : ℕ) (L : Set (List Bool)) :=
  ∀ x, tracked P m x → (x ∈ D.language ↔ x ∈ L)

def errors (D : Description) (m : ℕ) (L : Set (List Bool)) (u : ℕ) :=
  ((range u).filter fun i => ¬ (test P m i ∈ D.language ↔ test P m i ∈ L)).card

variable {L : Set (List Bool)}

theorem progression (hD : disagrees P D d m) (hm : 4 ≤ m)
    (hL : L ∈ DTIME encBits (· ^ d)) :
    ∃ b e : ℕ, ∀ j : ℕ,
      (test P m (b+2^e*j) ∈ D.language ↔ test P m (b+2^e*j) ∉ L) := by
  obtain ⟨q,N,h⟩ := disagreement P hD hm hL
  refine ⟨slot q N,(code q).length,fun j => ?_⟩
  rw [show slot q N + 2^(code q).length*j = slot q (N+j) by unfold slot; ring]
  exact h _ (Nat.le_add_right ..)

theorem density (hD : disagrees P D d m) (hm : 4 ≤ m)
    (hL : L ∈ DTIME encBits (· ^ d)) :
    ∃ b e : ℕ, ∀ u, (u-b)/2^e ≤ errors P D m L u := by
  obtain ⟨b,e,hp⟩ := progression P hD hm hL
  refine ⟨b,e,fun u => ?_⟩
  let M := (u-b)/2^e
  let f (j : ℕ) := b+2^e*j
  have hi : Function.Injective f := fun _ _ he =>
    Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel he)
  have hc : ((range M).image f).card = M := by rw [card_image_of_injective _ hi,card_range]
  change M ≤ _
  rw [← hc]
  apply card_le_card
  intro i h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
  · have ht : 2^e*j < u-b := lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) (by positivity))
      (Nat.mul_div_le _ _)
    unfold f
    omega
  exact fun he => iff_not_self (he.symm.trans (hp j))

theorem no_extension (hD : disagrees P D d m) (hm : 4 ≤ m)
    (he : restriction P D m L) : L ∉ DTIME encBits (· ^ d) := by
  intro hL
  obtain ⟨b,e,hp⟩ := progression P hD hm hL
  exact iff_not_self ((he _ ⟨_,rfl⟩).symm.trans (hp 0))

def lengthOnly (d m : ℕ) : Set (List Bool) :=
  {x | choice P d m x.length = P.yes}

theorem lengthOnly_poly (d m : ℕ) : lengthOnly P d m ∈ Cslib.Complexity.P encBits := by
  have ht := (choice_time P d m).comp ComputableInPolyTime.length_bits
  exact ⟨_,ht.beq (.const P.yes),fun _ => beq_iff_eq.symm⟩

theorem lengthOnly_exact (hD : disagrees P D d m) (hm : 4 ≤ m) :
    restriction P D m (lengthOnly P d m) := by
  rintro _ ⟨i,rfl⟩
  rw [hD,← choice_item P d hm i]
  change P.item (m+1+i) ∈
    (pick A B (choice P d m (P.item (m+1+i)).length)).language ↔
      choice P d m (P.item (m+1+i)).length = P.yes
  exact P.response _ (by omega) _

theorem lengthOnly_gap (hD : disagrees P D d m) (hm : 4 ≤ m) :
    lengthOnly P d m ∈ Cslib.Complexity.P encBits ∧ lengthOnly P d m ∉ DTIME encBits (· ^ d) :=
  ⟨lengthOnly_poly P d m,no_extension P hD hm (lengthOnly_exact P hD hm)⟩

end Degree

end PrefixGeometry

end QGCT.Cycles
