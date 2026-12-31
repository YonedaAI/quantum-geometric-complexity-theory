module

public import QGCT.Cycles.SatHalf
public import QGCT.Cycles.SatPrecision

/-!
# Half-width SAT measurements via arithmetic probes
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

namespace Frame

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)


theorem compares_iff {f g : Predicate n r} {d : ℕ} :
    compares f g d ↔ ∀ S : Finset (Fin n), S.card ≤ d →
      wireL h s (readout f) (insertNone S) = wireL h t (readout g) (insertNone S) := by
  constructor
  · intro he S hs
    exact (matching_L_iff h s t _ _ _).mp (he S hs) _ (Subset.refl _)
  intro he S hs
  rw [matching_L_iff h s t]
  intro T ht
  by_cases hn : none ∈ T
  · have hh : eraseNone T ⊆ S := fun i hi =>
      some_mem_insertNone.mp (ht (mem_eraseNone.mp hi))
    have := he _ ((card_le_card hh).trans hs)
    rwa [insertNone_eraseNone,insert_eq_of_mem hn] at this
  rw [wireL_eq_iff_moment,walshMoment,walshMoment]
  apply sum_congr rfl
  intro u _
  apply prod_congr rfl
  rintro (_|i) hi
  · exact (hn hi).elim
  rfl

theorem half_frob (g : Predicate n n) :
    (∀ S : Finset (Fin n), S.card ≤ (n+1)/2 →
      SimultaneousFrob h s (readout (rows sat n)) (readout g) (insertNone S)) ↔
      SimultaneousFrob h s (readout (rows sat n)) (readout g) univ := by
  have he : insertNone (univ : Finset (Fin n)) = univ := by ext (_|i) <;> simp
  conv_rhs => rw [← he]
  simp only [simultaneous_iff]
  exact half g

theorem half_local (g : Predicate n n) {P : Place k} (hp : Odd (degree P)) :
    (∀ S : Finset (Fin n), S.card ≤ (n+1)/2 →
      coeff (degree P) (probeFactor h s (parityProbe (readout (rows sat n)) (insertNone S)) P) =
      coeff (degree P) (probeFactor h t (parityProbe (readout g) (insertNone S)) P)) ↔
      matching (rows sat n) g univ := by
  simp only [← probeFactor_eq_iff_coeff,probeFactor_odd_iff h s t _ _ hp]
  rw [← half,compares_iff h s t]
  rfl

theorem half_strict (g : Predicate n n) :
    (∀ S : Finset (Fin n), S.card ≤ (n+1)/2 →
      ‖coeff 1 (wireL h s (readout (rows sat n)) (insertNone S)) -
        coeff 1 (wireL h t (readout g) (insertNone S))‖ < 2 * (Nat.card k : ℝ)) ↔
      matching (rows sat n) g univ := by
  rw [← half,compares_iff h s t]
  constructor
  · exact fun he S hs => strict_readout h s t (he S hs)
  intro he S hs
  rw [he S hs,sub_self,norm_zero]
  have : 0 < (Nat.card k : ℝ) := by exact_mod_cast Nat.card_pos
  positivity

theorem half_strict_grid {D : Description} {m : ℕ} (hd : D.length = Polynomial.X)
    (he : ∀ n ≤ m, ∀ S : Finset (Fin n), S.card ≤ (n+1)/2 →
      ‖coeff 1 (wireL h s (readout (rows sat n)) (insertNone S)) -
        coeff 1 (wireL h t (readout (rows D n)) (insertNone S))‖ < 2 * (Nat.card k : ℝ))
    (K : Type*) [Field K] (c : ℕ) :
    grid sat c m K = grid D c m K :=
  prefix_grid hd (fun _ hn => (glue_masks _).mpr ((half_strict h s t _).mp (he _ hn))) K c

end Frame

end PrefixGeometry

end QGCT.Cycles
