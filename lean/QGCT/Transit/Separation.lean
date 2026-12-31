module

public import QGCT.Transit.Report

/-!
# A clocked two-way reader must err on the opposed unit clauses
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

namespace Reader

open QGCT.Catalog.Split (Name head tail middle sample span sample_length sample_sat)
open Filter
variable (R : Reader Q) (q : Q)

def Tests (d T : ℕ) :=
  ∀ i j : Name d, R.run ((sample 0 i j).map eBit) T q 1 = true ↔ i ≠ j

def first {d : ℕ} (i : Name d) : List ℕ := (head i ++ middle 0).map eBit
def last {d : ℕ} (j : Name d) : List ℕ := (tail j).map eBit

theorem split {d : ℕ} (i j : Name d) :
    (sample 0 i j).map eBit = first i ++ last j := by
  rw [sample,List.map_append]
  rfl

theorem different {d : ℕ} (h : R.Tests q d T) :
    Function.Injective (fun i : Name d => R.report T (first i)) := by
  intro i j he
  by_contra hn
  have hl : (first i).length = (first j).length := by simp [first]
  have ha := (h i j).mpr hn
  have hb := R.suffix hl he (last j) T le_rfl q 1 (.inl rfl)
  rw [← split,← split] at hb
  exact (h j j).mp (hb ▸ ha) rfl

def capacity (s T : ℕ) := ((T+1)*(s+1)+1)^(s*2)

theorem ceiling [Fintype Q] {d : ℕ} (h : R.Tests q d T) :
    2^d ≤ capacity (Fintype.card Q) T := by
  have ht := Fintype.card_le_of_injective _ (R.different q h)
  rw [messages,Fintype.card_fin] at ht
  exact ht

theorem bound (s : ℕ) {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∀ᶠ d : ℕ in atTop, capacity s (f (span d 0)) < 2^d := by
  apply PolynomiallyBounded.eventually_lt_two_pow
  unfold capacity span
  fun_prop

theorem errors [Fintype Q] {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∀ᶠ d : ℕ in atTop, ∃ i j : Name d,
      ¬ (R.run ((sample 0 i j).map eBit) (f (span d 0)) q 1 = true ↔
        sample 0 i j ∈ sat.language) := by
  filter_upwards [bound (Fintype.card Q) hf] with d hd
  by_contra! hn
  exact hd.not_ge (R.ceiling q (fun i j => (hn i j).trans (sample_sat ..)))

end Reader
end QGCT.Transit
