module

public import QGCT.Transit.Simulate

/-!
# A quantitative obstruction for every description without work tape reuse
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Transit

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First
variable {Q : Type} {x y z : List ℕ} {p L T t : ℕ} {q : Q}
variable {d : Desc} {c : SCfg} {r : Entry}

open QGCT.Catalog.Split (Name sample span sample_length sample_sat)
open Filter

theorem states (d : Desc) :
    Fintype.card (State d) = ((pool d).card+2)*4 := by
  simp [State,Signal,Summary]

theorem space_bound (d : Desc) : Fintype.card (State d) ≤ (d.table.length+2)*4 := by
  rw [states]
  exact Nat.mul_le_mul_right 4 (Nat.add_le_add_right
    (card_image_le.trans (List.toFinset_card_le d.table)) 2)

theorem finite {i b m : ℕ} (h : Matches sat m i) (hl : limited (descAt i))
    (hb : span b 0 ≤ m) :
    2^b ≤ Reader.capacity (((pool (descAt i)).card+2)*4) (Ladner.clock i (span b 0)) := by
  rw [← states]
  apply (reader _).ceiling (start (descAt i))
  intro a c
  rw [simulate_exact hl]
  have hh := matched h (w:=sample 0 a c) ((sample_length ..).le.trans hb)
  rw [sample_length] at hh
  exact hh.trans (sample_sat ..)

theorem eventual (hl : limited d) {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∀ᶠ b : ℕ in atTop, ∃ i j : Name b, ¬
      (Accepts d ((sample 0 i j).map eBit) (f (span b 0)) ↔ sample 0 i j ∈ sat.language) := by
  simpa only [simulate_exact hl] using (reader d).errors (start d) hf

theorem fails {i : ℕ} (hl : limited (descAt i)) :
    Uniform.Search.base i ≠ sat.language := by
  intro he
  have hp : PolynomiallyBounded (Ladner.clock i) := by
    unfold Ladner.clock
    fun_prop
  obtain ⟨b,j,k,hk⟩ := (eventual hl hp).exists
  have h := matched ((fixed_index sat i).mpr he (span b 0))
    (w:=sample 0 j k) (sample_length ..).le
  rw [sample_length] at h
  exact hk h
end QGCT.Transit
