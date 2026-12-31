module

public import QGCT.Supplement.Steps
public import QGCT.Supplement.Linear
public import QGCT.Supplement.Readout

/-! Statements of the revised results in terms of the upstream objects. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 550
namespace YonedaAI

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Filter
open scoped Classical ComplexOrder

theorem first_columns (m n : ℕ) (hm : m ≤ 3) :
    (∃ i : Fin n, ∀ x : List Bool, x.length ≤ m →
      (pIndexed (i.val,x) = true ↔ cnfDecoder.decode x ∈ SAT)) ↔
      (if m < 2 then 6434027381 else 2143535781198407307336898788443777419426918266741) ≤ n := by
  have h := (QGCT.Prefix.cutoff_le QGCT.Prefix.sat n m).symm
  unfold QGCT.Prefix.Fits QGCT.Prefix.Matches at h
  simp only [QGCT.Prefix.sat_language] at h
  have he : QGCT.Prefix.cutoff QGCT.Prefix.sat m =
      (if m < 2 then 6434027381 else 2143535781198407307336898788443777419426918266741) := by
    interval_cases m
    · exact QGCT.ThirdCut.exact_empty.1
    · exact QGCT.ThirdCut.exact_empty.2
    · exact QGCT.ThirdCut.exact_value.1
    · exact QGCT.ThirdCut.exact_value.2
  rw [he] at h
  exact h

theorem short_catalog (i : ℕ) (hi : i+1 < 2^397) :
    ∃ x : List Bool, x.length ≤ 5 ∧
      ¬ (pIndexed (i,x) = true ↔ cnfDecoder.decode x ∈ SAT) := by
  exact QGCT.FixedWidth.error hi

theorem fifth_catalog (i : ℕ) (hi : i+1 < 2^493) :
    ∃ x : List Bool, x.length ≤ 118 ∧
      ¬ (pIndexed (i,x) = true ↔ cnfDecoder.decode x ∈ SAT) := by
  exact QGCT.Later.error_118 hi

theorem exact_rank_through_five (K : Type*) [Field K] (n : ℕ) (hn : 2^493 ≤ n) :
    (Matrix.of (fun (i : Fin (n+1)) (j : Fin 6) =>
      if ∃ a : Fin i.val, ∀ x : List Bool, x.length ≤ j.val →
          (pIndexed (a.val,x) = true ↔ cnfDecoder.decode x ∈ SAT)
      then (1 : K) else 0)).rank = 4 := by
  have h := QGCT.Later.rank_exact K (QGCT.AfterRelease.through_five.le.trans hn)
  unfold QGCT.Prefix.grid QGCT.Prefix.Fits QGCT.Prefix.Matches at h
  simp only [QGCT.Prefix.sat_language] at h
  exact h

theorem fifth_rank (K : Type*) [Field K] :
    ∀ᶠ n : ℕ in atTop, 5 ≤
      (Matrix.of (fun i j : Fin (n+1) =>
        if ∃ a : Fin i.val, ∀ x : List Bool, x.length ≤ j.val →
            (pIndexed (a.val,x) = true ↔ cnfDecoder.decode x ∈ SAT)
        then (1 : K) else 0)).rank := by
  have h := QGCT.Later.eventually_five K
  unfold QGCT.Prefix.grid QGCT.Prefix.Fits QGCT.Prefix.Matches at h
  simp only [QGCT.Prefix.sat_language] at h
  exact h

theorem restricted_error (i : ℕ)
    (h : let d := Turing.MultiTapeTM.Universal.decodeDesc (undelimit (Ladner.word i))
         d.tapes = 0 ∨
           (∀ r ∈ d.table, ∀ e ∈ r.2.workTapes, ¬ ∃ v, e.1 = some (some v)) ∨
           (∀ r ∈ d.table, ∀ e ∈ r.2.workTapes, e.2 ≠ .neg) ∨
           (∀ r ∈ d.table, ∀ e ∈ r.2.workTapes, e.2 ≠ .pos)) :
    ∃ x : List Bool, x.length ≤ (Ladner.word i).length / 2 + 50 ∧
      ¬ (pIndexed (i,x) = true ↔ cnfDecoder.decode x ∈ SAT) := by
  apply QGCT.SourceLength.failure
  rcases h with hz | hm | hl | hr
  · exact .inl hz
  · exact .inr ⟨.mark, hm⟩
  · exact .inr ⟨.left, hl⟩
  · exact .inr ⟨.right, hr⟩

theorem strict_readout (F : Finset (Finset ℕ)) (hf : F.Nonempty)
    (b : ℝ) (hb : 0 ≤ b) (hu : b < 1) :
    let J := ↥(F.biUnion id) → Bool
    let z := fun (q : J) (S : ↥F) => ∏ i : ↥(F.biUnion id),
      if i.val ∈ S.val ∧ q i = true then (-1:ℝ) else 1
    let expenses := {n : ℕ | ∃ (A : Type) (_ : Fintype A) (label : ↥F → A) (D : A → Type)
        (_ : ∀ k, Fintype (D k)) (_ : ∀ k, DecidableEq (D k))
        (ρ : ∀ i, Matrix (D (label i)) (D (label i)) ℂ)
        (P : J → ∀ k, Matrix (D k) (D k) ℂ),
      (∀ i, (ρ i).PosSemidef ∧ (ρ i).trace = 1) ∧
      (∀ j k, (P j k).PosSemidef ∧ (1 - P j k).PosSemidef) ∧
      b * Fintype.card (↥F) * Fintype.card J ≤
        ∑ j, ∑ i, z j i * (2 * (ρ i * P j (label i)).trace.re - 1) ∧
      n = ∑ k, Fintype.card (D k)}
    IsLeast expenses (sInf expenses) ∧ b^2 * F.card < ((sInf expenses : ℕ) : ℝ) := by
  exact ⟨QGCT.NameGrowth.price_spec F hu.le, QGCT.NameGrowth.price_strict hf hb hu⟩

theorem two_bit_optima :
    let X := Bool × Bool
    let χ := fun (q i : X) =>
      (if q.1 && i.1 then (-1:ℝ) else 1) * (if q.2 && i.2 then (-1:ℝ) else 1)
    let classical := {r : ℝ | ∃ (p : X → ℝ) (s : X → Bool → ℝ),
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ (∀ q a, |s q a| ≤ 1) ∧
      (∑ q, ∑ i, (1 + χ q i * (p i * s q true + (1-p i) * s q false))/2)/16 = r}
    let dim := fun b : ℝ => {n : ℕ | ∃ (A : Type) (_ : Fintype A) (label : X → A) (D : A → Type)
        (_ : ∀ k, Fintype (D k)) (_ : ∀ k, DecidableEq (D k))
        (ρ : ∀ i, Matrix (D (label i)) (D (label i)) ℂ)
        (P : X → ∀ k, Matrix (D k) (D k) ℂ),
      (∀ i, (ρ i).PosSemidef ∧ (ρ i).trace = 1) ∧
      (∀ j k, (P j k).PosSemidef ∧ (1 - P j k).PosSemidef) ∧
      b * Fintype.card X * Fintype.card X ≤
        ∑ j, ∑ i, χ j i * (2 * (ρ i * P j (label i)).trace.re - 1) ∧
      n = ∑ k, Fintype.card (D k)}
    let quantum := {p : ℝ | ∃ (b : ℝ) (n : ℕ), n ≤ 2 ∧ n ∈ dim b ∧ p = (1+b)/2}
    IsGreatest classical (13/16) ∧ IsGreatest quantum ((5+Real.sqrt 3)/8) ∧
      (13/16 : ℝ) < (5+Real.sqrt 3)/8 := by
  exact ⟨QGCT.NameGrowth.TwoBits.classical_optimal,
    QGCT.NameGrowth.TwoBits.quantum_optimal,QGCT.NameGrowth.TwoBits.strict_advantage⟩

end YonedaAI
