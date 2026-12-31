module

public import QGCT.Masking.QueryExperiment

/-!
# Sensitivity of a quantum experiment on a Hamming sphere

For N = 2ⁿ addresses and L = choose(N,m), every subfamily of the
sphere has incidence at most m L / N at each address. Multiplying
through by N gives finite bounds with no division or asymptotic
qualifications.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise

namespace Coherent

variable {n m t : ℕ} {g : BooleanFunction n}

def sphere (g : BooleanFunction n) (m : ℕ) : Finset (BooleanFunction n) :=
  {f | edits f g = m}

def differenceSet (g f : BooleanFunction n) : Finset (BitString n) := {x | f x ≠ g x}

theorem difference_injective (g : BooleanFunction n) : Function.Injective (differenceSet g) := by
  intro f h he
  funext x
  have hh : (f x ≠ g x) ↔ (h x ≠ g x) := by
    have := (show x ∈ differenceSet g f ↔ x ∈ differenceSet g h by rw [he])
    simpa only [differenceSet,mem_filter,mem_univ,true_and] using this
  revert hh
  cases f x <;> cases h x <;> cases g x <;> decide

theorem sphere_card (g : BooleanFunction n) (m : ℕ) : #(sphere g m) = (2^n).choose m := by
  have he : (sphere g m).image (differenceSet g) = univ.powersetCard m := by
    ext S
    constructor
    · intro h
      obtain ⟨f,hf,rfl⟩ := mem_image.mp h
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hf).2⟩
    intro h
    let f := fun x => if x ∈ S then !(g x) else g x
    have he : differenceSet g f = S := by
      ext x
      by_cases hx : x ∈ S <;> simp [differenceSet,f,hx]
    refine mem_image.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
    exact (congrArg card he).trans (mem_powersetCard.mp h).2
  have hh := congrArg card he
  rw [card_image_of_injective _ (difference_injective _),card_powersetCard] at hh
  simpa [BitString] using hh

theorem sphere_incidence (hm : 0 < m) (a : BitString n) :
    #{f ∈ sphere g m | f a ≠ g a} ≤ (2^n-1).choose (m-1) := by
  let s := ({a} : Finset (BitString n))
  have he := card_filter_powersetCard_subset s univ m (subset_univ _) (by simpa [s] using (show 1 ≤ m from hm))
  simp only [s,card_singleton,card_univ,BitString,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool] at he
  rw [← he,← card_image_of_injective _ (difference_injective g)]
  apply card_le_card
  intro S hS
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hS
  obtain ⟨hs,ha⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hs).2⟩,
    singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩

theorem incidence_mul (n : ℕ) (hm : 0 < m) :
    (2:ℝ)^n * ((2^n-1).choose (m-1) : ℝ) = m * ((2^n).choose m : ℝ) := by
  have hh := Nat.add_one_mul_choose_eq (2^n-1) (m-1)
  rw [Nat.sub_add_cancel (Nat.pow_pos (by decide : 0 < 2)),Nat.sub_add_cancel hm,mul_comm _ m] at hh
  exact_mod_cast hh

theorem Experiment.sphere_bound (E : Experiment n t) (g : BooleanFunction n) (hm : 0 < m) :
    2^n * (∑ f ∈ sphere g m, |E.accept g - E.accept f|) ≤
      8 * (t:ℝ)^2 * m * ((2^n).choose m : ℝ) := by
  apply (mul_le_mul_of_nonneg_left (E.absolute (g := g) (sphere_incidence hm))
    (by positivity : (0:ℝ) ≤ 2^n)).trans_eq
  rw [mul_comm ((2:ℝ)^n),mul_assoc,mul_comm _ ((2:ℝ)^n),incidence_mul n hm]
  ring

theorem Experiment.signed_bound (E : Experiment n t) {F : Finset (BooleanFunction n)}
    (hF : F ⊆ sphere g m) (hm : 0 < m) :
    2^n * |∑ f ∈ F, (E.accept g - E.accept f)| ≤
      4 * (t:ℝ)^2 * m * ((2^n).choose m : ℝ) := by
  have hb := E.signed (F := F) (g := g) (fun a =>
    (card_le_card (filter_subset_filter _ hF)).trans (sphere_incidence hm a))
  apply (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2^n)).trans_eq
  rw [mul_comm ((2:ℝ)^n),mul_assoc,mul_comm _ ((2:ℝ)^n),incidence_mul n hm]
  ring

end Coherent

end QGCT.Masking
