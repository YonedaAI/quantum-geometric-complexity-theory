module

public import QGCT.Cycles.SatRecognize
public import QGCT.Cycles.ProfileArithmetic

/-!
# Sparse simultaneous Frobenius tests recover the exact SAT prefix grid

Each mask permits a separate unconstrained change of basis. Agreement of
the first coefficient at one odd-degree place on its parity probes also
suffices. Equality through a length prefix gives an entrywise result.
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

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

theorem simultaneous_iff (f g : Predicate n r) (S : Finset (Fin n)) :
    SimultaneousFrob h s (readout f) (readout g) (insertNone S) ↔ matching f g S :=
  (balanced_iff_frob h s _ _ _).symm

theorem simultaneous_sat_iff (g : Predicate n n) :
    (∀ S ∈ masks n, SimultaneousFrob h s (readout (rows sat n)) (readout g) (insertNone S)) ↔
      SimultaneousFrob h s (readout (rows sat n)) (readout g) univ := by
  have he : insertNone (univ : Finset (Fin n)) = univ := by ext (_|i) <;> simp
  conv_rhs => rw [← he]
  simp only [simultaneous_iff]
  exact glue_masks g

theorem matching_L_iff (f g : Predicate n r) (S : Finset (Fin n)) :
    matching f g S ↔ ∀ T ⊆ insertNone S,
      wireL h s (readout f) T = wireL h t (readout g) T := by
  constructor
  · rintro ⟨π,hπ⟩
    intro T ht
    exact (wireL_eq_iff_moment h s t _ _ _).mpr (moment_of_balanced
      (S := (↑(insertNone S))) (f := readout f) (g := readout g) ⟨π,hπ⟩ ht)
  rw [matching, balanced_iff_L h s t (d := Fintype.card (Pair n r)) Nat.lt_two_pow_self]
  exact fun he T ht _ => he T ht

theorem matching_odd_iff (f g : Predicate n r) (S : Finset (Fin n)) {P : Place k}
    (hp : Odd (degree P)) :
    matching f g S ↔ ∀ T ⊆ insertNone S,
      coeff (degree P) (probeFactor h s (parityProbe (readout f) T) P) =
      coeff (degree P) (probeFactor h t (parityProbe (readout g) T) P) := by
  simp only [← probeFactor_eq_iff_coeff, probeFactor_odd_iff h s t _ _ hp]
  exact matching_L_iff h s t f g S

variable {D : Description} {m : ℕ}

theorem grid_of_frobenius (hd : D.length = Polynomial.X)
    (he : ∀ n ≤ m, ∀ S ∈ masks n, SimultaneousFrob h s
      (readout (rows sat n)) (readout (rows D n)) (insertNone S))
    (K : Type*) [Field K] (c : ℕ) :
    grid sat c m K = grid D c m K :=
  prefix_grid hd (fun n hn S hs => (simultaneous_iff h s _ _ _).mp (he n hn S hs)) K c

theorem grid_of_one_place (hd : D.length = Polynomial.X) {P : Place k} (hp : Odd (degree P))
    (he : ∀ n ≤ m, ∀ S ∈ masks n, ∀ T ⊆ insertNone S,
      coeff (degree P) (probeFactor h s (parityProbe (readout (rows sat n)) T) P) =
      coeff (degree P) (probeFactor h t (parityProbe (readout (rows D n)) T) P))
    (K : Type*) [Field K] (c : ℕ) :
    grid sat c m K = grid D c m K :=
  prefix_grid hd (fun n hn S hs => (matching_odd_iff h s t _ _ _ hp).mpr (he n hn S hs)) K c

end PrefixGeometry

end QGCT.Cycles
