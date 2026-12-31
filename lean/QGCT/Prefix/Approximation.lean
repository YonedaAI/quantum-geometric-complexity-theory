module

public import QGCT.Return.Circuit
public import QGCT.Uniform.Search

/-!
# A finite family of clocked programs must contain an exact decider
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

/-- Try the first c clocked machines on every word through length m. -/
def Matches (i : ℕ) :=
  ∀ x : List Bool, x.length ≤ m → (x ∈ Uniform.Search.base i ↔ x ∈ D.language)
def Fits := ∃ i : Fin c, Matches D m i.val

theorem restrict {i b : ℕ} (h : Matches D m i) (hb : b ≤ m) : Matches D b i :=
  fun x hx => h x (hx.trans hb)

theorem fixed_index (i : ℕ) :
    (∀ m, Matches D m i) ↔ Uniform.Search.base i = D.language := by
  constructor
  · intro h
    exact Set.ext fun x => h x.length x le_rfl
  exact fun h _ x _ => by rw [h]; exact Iff.rfl

theorem compact : (∀ m, Fits D c m) ↔ ∃ i : Fin c, Uniform.Search.base i.val = D.language := by
  constructor
  · intro h
    by_contra hn
    have hf (i : Fin c) : ∃ b, ¬ Matches D b i.val :=
      not_forall.mp fun he => hn ⟨i,(fixed_index D i.val).mp he⟩
    choose b hb using hf
    obtain ⟨i,hi⟩ := h (univ.sup b)
    exact hb i (restrict D _ hi (le_sup (f:=b) (mem_univ i)))
  rintro ⟨i,hi⟩ b
  exact ⟨i,(fixed_index D _).mpr hi b⟩

theorem polynomial : D.language ∈ P encBits ↔ ∃ c, ∀ m, Fits D c m := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Uniform.Search.exhaustive h
    exact ⟨i+1,(compact D _).mpr ⟨⟨i,lt_add_one _⟩,hi⟩⟩
  rintro ⟨c,hc⟩
  obtain ⟨i,hi⟩ := (compact D c).mp hc
  rw [← hi]
  exact Uniform.Search.base_poly i.val

theorem uniform :
    YonedaAI.UniformGoal ↔ ∃ d : Description, ∀ c, ∃ m, ¬ Fits d c m := by
  rw [YonedaAI.uniform_detector 2 (by decide)]
  simp only [Pairing.detected_eq (by decide : 2 ≠ 0), polynomial,not_exists,not_forall]
end QGCT.Prefix
