module

public import QGCT.Prefix.Transfer
public import QGCT.Uniform.Atoms

/-!
# Every fixed input prefix is eventually covered by the machine catalog
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Prefix

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Complexity.UniformDiagonalization
open QGCT.Routing QGCT.Cycles.Switching QGCT.Return
variable (D : Description) (c m : ℕ)

open Filter

theorem more {a : ℕ} (hac : a ≤ c) (h : Fits D a m) : Fits D c m := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i.castLE hac,hi⟩

theorem fewer {b : ℕ} (h : Fits D c m) (hb : b ≤ m) : Fits D c b := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,restrict D m hi hb⟩

theorem memorized : ∃ b, Fits D b m := by
  let A : Set (List Bool) := {x | x ∈ D.language} ∩ Set.range (word m)
  have hp : A ∈ P encBits :=
    ((Set.finite_range (word m)).subset Set.inter_subset_right).mem_P
  obtain ⟨i,hi⟩ := Uniform.Search.exhaustive hp
  refine ⟨i+1,⟨i,Nat.lt_succ_self _⟩,?_⟩
  intro x hx
  change x ∈ Uniform.Search.base i ↔ _
  rw [hi]
  exact ⟨fun h => h.1, fun h => ⟨h,includes m x hx⟩⟩

theorem machine_limit : ∀ᶠ b in atTop, chance D b m = 1 := by
  obtain ⟨a,ha⟩ := memorized D m
  filter_upwards [eventually_ge_atTop a] with b hb
  exact (one_iff D b m).mpr (more D b m hb ha)

theorem input_limit (hc : ∃ n, ¬ Fits D c n) :
    ∀ᶠ n in atTop, chance D c n = 0 := by
  obtain ⟨m,hm⟩ := hc
  filter_upwards [eventually_ge_atTop m] with b hb
  exact (zero_iff D c b).mpr (fun h => hm (fewer D c b h hb))

theorem dichotomy : (∀ n, chance D c n = 1) ∨ ∀ᶠ n in atTop, chance D c n = 0 := by
  by_cases h : ∀ n, Fits D c n
  · exact Or.inl (fun n => (one_iff D c n).mpr (h n))
  exact Or.inr (input_limit D c (not_forall.mp h))

theorem eventually_all (h : D.language ∈ P encBits) :
    ∀ᶠ b in atTop, ∀ n, chance D b n = 1 := by
  obtain ⟨c,hc⟩ := (polynomial D).mp h
  filter_upwards [eventually_ge_atTop c] with b hb n
  exact (one_iff D b n).mpr (more D b n hb (hc n))

theorem eventually_none (h : D.language ∉ P encBits) (c : ℕ) :
    ∀ᶠ n in atTop, chance D c n = 0 :=
  input_limit D c (not_forall.mp (fun he => h ((polynomial D).mpr ⟨c,he⟩)))
end QGCT.Prefix
