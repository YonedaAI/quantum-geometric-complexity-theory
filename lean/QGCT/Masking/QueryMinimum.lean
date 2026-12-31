module

public import QGCT.Masking.QueryClassifier
public import QGCT.Masking.QueryBarrier

/-!
# Minimum-circuit-size and minimum-price predicates on explicit tables

The input length of the classifiers is m = 2ⁿ. The parameter k is
the logarithmic upper bound on the number of yes tables. The circuit
lower bounds are linear in m up to an additive correction.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments QGCT.Batch QGCT.Voting Cslib.Circuits
open scoped Classical

namespace Coherent.Table

variable {n m s k : ℕ} (e : BitString n ≃ Fin m) [NeZero m]

def circuits (n s : ℕ) := {g : BooleanFunction n | Small s g}.toFinset

def prices (n s : ℕ) := {g : BooleanFunction n | Cheap s g}.toFinset

@[simp] theorem in_circuits (g : BooleanFunction n) :
    g ∈ circuits n s ↔ size g ≤ s := by rw [circuits,Set.mem_toFinset]; rfl

@[simp] theorem in_prices (g : BooleanFunction n) :
    g ∈ prices n s ↔ maximumPrice {g} ≤ (s:ℝ) := by rw [prices,Set.mem_toFinset]; rfl

theorem circuits_card (n s : ℕ) : #(circuits n s) ≤ 2^circuitBits n s := by
  rw [circuits,Set.toFinset_card]
  exact small_card n s

theorem prices_card (n s : ℕ) : #(prices n s) ≤ 2^classExponent n s := by
  rw [prices,Set.toFinset_card]
  exact class_card n s

theorem nonempty_classes (h : 0 < n ∨ 0 < s) :
    (circuits n s).Nonempty ∧ (prices n s).Nonempty := by
  obtain ⟨g,hg⟩ : ∃ g : BooleanFunction n, size g ≤ s := by
    rcases h with hn|hs
    · let i : Fin n := ⟨0,hn⟩
      refine ⟨fun x => x i,?_⟩
      exact (Synthesis.of_mem (s := inputs n) (f := fun x => x i) ⟨i,rfl⟩).complexity_le.trans
        (Nat.zero_le _)
    exact ⟨fun _ => false,(Synthesis.const (s := inputs n) false).complexity_le.trans hs⟩
  exact ⟨⟨g,(in_circuits g).mpr hg⟩,⟨g,(in_prices g).mpr
    ((maximum_complexity g).trans (Nat.cast_le.mpr hg))⟩⟩

structure Barriers (C : Finset (BooleanFunction n)) (k : ℕ) : Prop where
  circuit : m ≤ k + 1 + size (classifier e C)
  quantum : m ≤ k + 12 * minimumBitQueries (classifier e C)^2
  one_sided : ∀ {t : ℕ} (E : Experiment n t), (∀ f ∉ C, E.accept f = 0) →
    (∃ g, 0 < E.accept g) → m ≤ t + k
  panel : ∀ {I : Type} [Fintype I] (P : Panel n I), P.separates C → (m:ℝ) ≤ k + 8*P.budget
  certifier : ∀ R : BooleanFunction m, (∀ g, R (encode e g) = true → g ∈ C) →
    (∃ g, R (encode e g) = true) → m ≤ k + 1 + size R

theorem barriers {C : Finset (BooleanFunction n)} (hc : #C ≤ 2^k) (h₀ : C.Nonempty) :
    Barriers e C k where
  circuit := classifier_size e hc h₀
  quantum := classifier_queries e hc h₀
  one_sided E hz hg := (length_eq e).le.trans (E.one_sided hc hz hg.choose_spec)
  panel P h := by
    have he : (m:ℝ) = 2^n := by exact_mod_cast length_eq e
    exact he.le.trans (P.boundary hc h₀ h)
  certifier _ := certifier_size e hc

/-- Simultaneous bounds for ordinary circuit size and maximum batch
price, with independent counting corrections for the two classes. -/
theorem minimum_barriers (h : 0 < n ∨ 0 < s) :
    Barriers e (circuits n s) (circuitBits n s) ∧
      Barriers e (prices n s) (classExponent n s) :=
  ⟨barriers e (circuits_card n s) (nonempty_classes h).1,
   barriers e (prices_card n s) (nonempty_classes h).2⟩

theorem explicit_barriers {j u : ℕ} (hn : 4*j+20 ≤ n) (hu : u = 2^j) :
    Barriers e (circuits n (u^2)) (193*n*u^2) ∧ Barriers e (prices n u) (193*n*u^2) := by
  obtain ⟨hc,hp⟩ := width_count hn hu
  have h : 0 < n := by omega
  exact ⟨barriers e ((circuits_card ..).trans (Nat.pow_le_pow_right (by decide) hc))
    (nonempty_classes (.inl h)).1,
    barriers e ((prices_card ..).trans (Nat.pow_le_pow_right (by decide) hp))
    (nonempty_classes (.inl h)).2⟩

end Coherent.Table

end QGCT.Masking
