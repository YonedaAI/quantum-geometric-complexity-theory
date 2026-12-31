module

public import QGCT.Moments.Equivalent
public import QGCT.Moments.Classes

/-!
# Structural transfer on actual NP verifiers

A test may be any property implied by the public comparison that also
excludes the target from the comparison family. The same finite bounds
give equivalences for ordinary circuits and amortized wire-pool prices.
The second obstruction is sufficient for the first. Neither existence
assertion for an NP verifier is an assumption of the transfer theorem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Cslib.Circuits
open Cslib.Circuits.Boolean QGCT.Batch QGCT.Voting
open scoped Classical

namespace QGCT.Moments

abbrev Test := (n m k : ℕ) → Probe n m → BooleanFunction n → (BooleanFunction n → Prop) → Prop

def Valid (T : Test) : Prop :=
  ∀ {n m k : ℕ}, 0 < m → ∀ (f : BooleanFunction n) (z : Fin m → BitString n)
    (H : BooleanFunction n → Prop),
    (Pass k (labelled f z) H → T n m k (labelled f z) f H) ∧
    (T n m k (labelled f z) f H → ¬ H f)

def Certificate (T : Test) {n : ℕ} (m k : ℕ) (f : BooleanFunction n)
    (H : BooleanFunction n → Prop) : Prop :=
  ∃ z : Fin m → BitString n, T n m k (labelled f z) f H

def ordinary (T : Test) (F : Tables) : Prop :=
  ∀ d t : ℕ, ∃ n ≥ t, Certificate T (tests n (n+2) (circuitBits n (n^d)))
    (halfOrder n) (F n) (Small (n^d))

def amortized (T : Test) (F : Tables) : Prop :=
  ∀ d t : ℕ, ∃ n ≥ t, Certificate T (tests n (n+2) (classExponent n (n^d)))
    (halfOrder n) (F n) (Cheap (n^d))

variable {n m B k q s : ℕ} {T : Test} {f : BooleanFunction n} {H : BooleanFunction n → Prop}

theorem tests_pos (hB : 0 < B) (n q : ℕ) : 0 < tests n B q := by
  unfold tests Game.samples
  positivity

theorem Valid.of_public (h : ∀ {n m k : ℕ}, 0 < m → ∀ (f : BooleanFunction n)
    (z : Fin m → BitString n) (H : BooleanFunction n → Prop),
    Pass k (labelled f z) H ↔ T n m k (labelled f z) f H) : Valid T := by
  intro n m k hm f z H
  exact ⟨(h hm f z H).mp, fun h' hf =>
    labelled_high f z ((h hm f z H).mpr h' f hf)⟩

theorem Valid.excludes (hT : Valid T) (hm : 0 < m)
    (h : Certificate T m k f H) : ¬ H f := by
  obtain ⟨z,hz⟩ := h
  exact (hT hm f z H).2 hz

theorem Valid.alternative (hT : Valid T) [Fintype {g // H g}]
    (hH : Fintype.card {g // H g} ≤ 2^q) (hB : 0 < B) (hr : Resolves n B k)
    (f : BooleanFunction n) :
    (∃ v : Fin (Game.samples B n) → Candidate H, majority (fun i => vote (v i)) = f) ∨
      Certificate T (tests n B q) k f H := by
  apply (fixed_threshold hH hB hr f).imp_right
  intro h
  obtain ⟨z,hz⟩ := (detects_pass _ _).mp h
  exact ⟨z,(hT (tests_pos hB n q) f z H).1 hz⟩

theorem Valid.ordinary_iff (hT : Valid T) (F : Tables) :
    ordinary T F ↔ ¬ PolynomiallyBounded (fun n => size (F n)) := by
  apply obstruction_iff _ (fun n s => Certificate T (tests n (n+2) (circuitBits n s))
    (halfOrder n) (F n) (Small s))
  · exact fun _ _ h => lt_of_not_ge (hT.excludes (tests_pos (Nat.succ_pos _) _ _) h)
  intro n s h
  rcases hT.alternative (small_card n s) (Nat.succ_pos _) (resolves n) (F n) with
    ⟨v,hv⟩|hc
  · exact False.elim (h.not_ge (hv ▸ ensemble_bound v))
  exact hc

theorem Valid.amortized_iff (hT : Valid T) (F : Tables) :
    amortized T F ↔ ¬ PolynomiallyBounded (fun n => batchSize (F n)) := by
  apply obstruction_iff _ (fun n s => Certificate T (tests n (n+2) (classExponent n s))
    (halfOrder n) (F n) (Cheap s))
  · exact fun _ _ h => Nat.lt_ceil.mpr
      (lt_of_not_ge (hT.excludes (tests_pos (Nat.succ_pos _) _ _) h))
  intro n s h
  rcases hT.alternative (H := Cheap s) (class_card n s) (Nat.succ_pos _) (resolves n)
      (F n) with ⟨v,hv⟩|hc
  · exact False.elim ((Nat.lt_ceil.mp h).not_ge (hv ▸ batch_ensemble v))
  exact hc

theorem Valid.np_transfer (hT : Valid T) :
    (¬ NP encBits ⊆ PPolyOn encBits) ↔ ∃ D : Description, ordinary T D.language.slice := by
  rw [np_criterion]
  simp_rw [circuit_obstruction, hT.ordinary_iff]

theorem Valid.separation (hT : Valid T) {D : Description} (h : ordinary T D.language.slice) :
    P encBits ≠ NP encBits :=
  implies_separation ((circuit_obstruction _).mpr ((hT.ordinary_iff _).mp h))

theorem Valid.batch_separation (hT : Valid T) {D : Description}
    (h : amortized T D.language.slice) : P encBits ≠ NP encBits :=
  implies_separation ((batch_obstruction _).mpr ((hT.amortized_iff _).mp h)).circuit

def orbitTest : Test := fun _ _ k D f H => D.Outside k f H
def minorTest : Test := fun _ _ k D f H => D.ByMinor k f H
def equationTest : Test := fun _ _ k D f H => D.BoundedEquation k f H
def quantumTest : Test := fun n _ k D _ H => ∀ g, H g → 2*(2:ℝ)^n * D.interference g k < 1

theorem valid_orbit : Valid orbitTest := by
  intro n m k _ f z H
  exact ⟨fun h => (labelled f z).equation_outside f H ((pass_equation f z H).mp h),
    (labelled f z).outside_escapes f H⟩

theorem valid_minor : Valid minorTest := Valid.of_public fun _ f z H => pass_minor f z H
theorem valid_equation : Valid equationTest := Valid.of_public fun _ f z H => pass_equation f z H
theorem valid_quantum : Valid quantumTest :=
  Valid.of_public fun hm f z H => pass_quantum H (labelled f z) hm

theorem orbit_criterion :
    (¬ NP encBits ⊆ PPolyOn encBits) ↔ ∃ D : Description, ordinary orbitTest D.language.slice :=
  valid_orbit.np_transfer

theorem minor_criterion :
    (¬ NP encBits ⊆ PPolyOn encBits) ↔ ∃ D : Description, ordinary minorTest D.language.slice :=
  valid_minor.np_transfer

theorem quantum_criterion :
    (¬ NP encBits ⊆ PPolyOn encBits) ↔ ∃ D : Description, ordinary quantumTest D.language.slice :=
  valid_quantum.np_transfer

end QGCT.Moments
