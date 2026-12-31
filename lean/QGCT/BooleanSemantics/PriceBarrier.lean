module

public import QGCT.BooleanSemantics.CycleBound
public import QGCT.BooleanSemantics.Hamiltonian
public import QGCT.Transfer.Prices
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Computability.Circuit.Synthesis

/-!
# Low semantic layers cannot certify superpolynomial gate prices

An exact-cycle matrix and the existence predicate have the same layers through
degree `m`. More generally, deleting at most `d` edges and then testing for an
exact cycle agrees with existence on every input of weight at most `m + d`.
For fixed `d` this gives polynomial-size witnesses for the whole low jet, even
though the two original predicates already disagree at degree `m + 1`.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open MvPolynomial Finset Cslib Cslib.Circuits
open Cslib.Circuits.Boolean (interpretation)
open Cslib.Circuits.IncidenceCNF (cycleFn)
open Cslib.BitString (bitVal multilinearExtension)

variable {n m d : ℕ}

/-- Only the singleton price is assumed to depend on semantic layers. Prices of
larger pools are unrestricted apart from the usual gate-price axioms. -/
def LayerPrice (R : Type*) [CommRing R] (D : ℕ) (P : Price n) : Prop :=
  ∀ f g : BooleanFunction n,
    (∀ i ≤ D, homogeneousComponent i (multilinearExtension fun x => bitVal R (f x)) =
      homogeneousComponent i (multilinearExtension fun x => bitVal R (g x))) →
    P.value {f} = P.value {g}

variable {R : Type*} [CommRing R]

theorem LayerPrice.directedHamiltonian_eq {P : Price (m * m)} (h : LayerPrice R m P) :
    P.value {directedHamiltonian m} = P.value {cycleFn m} :=
  h _ _ (directedHamiltonian_components R m)

theorem LayerPrice.directedHamiltonian_le {P : Price (m * m)} (h : LayerPrice R m P) :
    P.value {directedHamiltonian m} ≤ 4 * m ^ 3 + 5 * m ^ 2 + 6 * m + 5 := by
  rw [h.directedHamiltonian_eq]
  exact (P.circuit_bound _).trans (cycleFn_complexity_le m)

/-- An optional coordinate in each of `d` slots specifies which bits are suppressed. -/
abbrev Mask (n d : ℕ) := Fin d → Option (Fin n)

def masked (b : Mask n d) (x : BitString n) : BitString n :=
  fun i => if ∃ j, b j = some i then false else x i

theorem masked_subset (b : Mask n d) (x : BitString n) :
    ones (masked b x) ⊆ ones x := by
  intro i hi
  simp only [mem_ones, masked] at hi
  split_ifs at hi
  exact mem_ones.mpr hi

/-- Any prescribed set of at most `d` deleted coordinates can be listed. -/
theorem exists_mask (S : Finset (Fin n)) (hS : S.card ≤ d) :
    ∃ b : Mask n d, ∀ i, (∃ j, b j = some i) ↔ i ∈ S := by
  let e := Fintype.equivFin S
  have hcard : Fintype.card S ≤ d := by simpa using hS
  let b : Mask n d := fun j =>
    if h : j.val < Fintype.card S then some (e.symm ⟨j.val, h⟩).val else none
  refine ⟨b, fun i => ?_⟩
  constructor
  · rintro ⟨j, hj⟩
    unfold b at hj
    split_ifs at hj with h
    exact Option.some.inj hj ▸ (e.symm ⟨j.val, h⟩).property
  · intro hi
    let j := e ⟨i, hi⟩
    refine ⟨⟨j.val, j.isLt.trans_le hcard⟩, ?_⟩
    simp only [b, dite_eq_left j.isLt]
    exact congrArg (fun z : ↥S => some z.val) (e.symm_apply_apply ⟨i, hi⟩)

/-- A table accepting when a mask of length `d` exposes a witness. -/
def maskedTest (d : ℕ) (f : BooleanFunction n) : BooleanFunction n :=
  fun x => decide (∃ b : Mask n d, f (masked b x) = true)

/-- Masking `d` coordinates recovers the upward closure on the entire ball of
radius `m + d` if every witness has weight `m`. -/
theorem Uniform.maskedTest_eq {f : BooleanFunction n} (hf : Uniform f m) (x : BitString n)
    (hx : (ones x).card ≤ m + d) : maskedTest d f x = upward f x := by
  rw [Bool.eq_iff_iff, upward_iff, maskedTest, decide_eq_true_eq]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨_, hb, masked_subset b x⟩
  · rintro ⟨y, hy, hsub⟩
    have hcard : (ones x \ ones y).card ≤ d := by
      rw [card_sdiff_of_subset hsub, hf y hy]
      omega
    obtain ⟨b, hb⟩ := exists_mask _ hcard
    have he : masked b x = y := by
      funext i
      simp only [masked, hb, mem_sdiff, mem_ones]
      have hxy : y i = true → x i = true := fun hi => mem_ones.mp (hsub (mem_ones.mpr hi))
      cases hx' : x i <;> cases hy' : y i <;> simp [hx', hy'] at hxy ⊢
    exact ⟨b, by rw [he, hy]⟩

/-- One shared constant supplies every suppressed bit in every copy. -/
theorem maskedTest_complexity_le (d : ℕ) (f : BooleanFunction n) :
    complexity interpretation (single (maskedTest d f)) ≤
      1 + ((n + 1) ^ d * (complexity interpretation (single f) + 1) + 1) := by
  obtain ⟨c, hc, hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
  let s := inputs n ∪ ({fun _ => false} : Pool n)
  have hmask (b : Mask n d) : Synthesis interpretation s {fun x => f (masked b x)} c.size := by
    have hmem (i : Fin n) : (fun x => masked b x i) ∈ s := by
      unfold masked
      by_cases hi : ∃ j, b j = some i
      · simp only [hi, ite_true]
        exact Set.mem_union_right _ rfl
      · simp only [hi, ite_false]
        exact Set.mem_union_left _ ⟨i, rfl⟩
    apply (Synthesis.circuit (I := interpretation) c _ hmem).mono Set.Subset.rfl _
      (le_refl _)
    exact Set.singleton_subset_iff.mpr ⟨0, funext fun x => congrFun (hc (masked b x)) 0⟩
  have h := (Synthesis.const (s := inputs n) false).trans
    (Synthesis.exists_mem univ (fun b x => f (masked b x)) (fun _ => c.size)
      (fun b _ => hmask b))
  simpa [maskedTest, Mask, Fintype.card_fun, hs] using! h.complexity_le

/-- Even the first `d` layers beyond the Hamiltonian polynomial cannot support
a superpolynomial price when `d` is fixed. -/
theorem LayerPrice.directedHamiltonian_slack_le {P : Price (m * m)}
    (h : LayerPrice R (m + d) P) :
    P.value {directedHamiltonian m} ≤
      1 + ((m * m + 1) ^ d * (4 * m ^ 3 + 5 * m ^ 2 + 6 * m + 5 + 1) + 1) := by
  have he : P.value {maskedTest d (cycleFn m)} = P.value {directedHamiltonian m} := by
    apply h
    exact (agreement_iff_components _ _ _).mp fun x hx =>
      congrArg (bitVal R) ((cycleFn_uniform m).maskedTest_eq x hx)
  rw [← he]
  exact (P.circuit_bound _).trans ((maskedTest_complexity_le d _).trans
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (cycleFn_complexity_le m) _)) _) _))

/-- The family statement uses CSLib's polynomial-boundedness predicate. -/
theorem polynomiallyBounded_layerPrice (d : ℕ) (P : ∀ m, Price (m * m))
    (h : ∀ m, LayerPrice R (m + d) (P m)) :
    PolynomiallyBounded (fun m => (P m).value {directedHamiltonian m}) := by
  have hb : PolynomiallyBounded
      (fun m => 1 + ((m * m + 1) ^ d * (4 * m ^ 3 + 5 * m ^ 2 + 6 * m + 5 + 1) + 1)) := by
    fun_prop
  exact hb.mono_of_le fun m => (h m).directedHamiltonian_slack_le

end QGCT.BooleanSemantics
