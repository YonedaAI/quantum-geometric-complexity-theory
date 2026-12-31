module

public import QGCT.BooleanSemantics.Section
public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Computability.Circuit.Pi

/-!
# Finite-order Boolean lifts with a logarithmic gate overhead

The same CSLib De Morgan DAG has Boolean and polynomial interpretations. The
polynomial interpretation uses multiplication for AND and the complement of
the product of complements for OR. A single-output DAG can be extended by two
gates per round, with each new gate reading the preceding wire twice.
The minimum cost of realizing the canonical lift is therefore between ordinary
Boolean complexity and this complexity plus twice the upper binary logarithm.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open MvPolynomial
open Cslib.Circuits
open Cslib.Circuits.Boolean (signature interpretation)
open Cslib.BitString (bitVal bitPoint boolIdeal mem_boolIdeal_iff_forall_eval_bitPoint
  multilinearExtension eval_multilinearExtension)

variable {n o k : ℕ}

/-- De Morgan gates evaluated in a commutative ring, including polynomial rings. -/
def liftedGates (R : Type*) [CommRing R] : Interpretation signature R
  | .const b, _ => bitVal R b
  | .not, x => 1 - x 0
  | .and, x => x 0 * x 1
  | .or, x => 1 - (1 - x 0) * (1 - x 1)

/-- Ring homomorphisms commute with lifted evaluation. -/
def liftedHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    Homomorphism (liftedGates R) (liftedGates S) where
  map := φ
  homomorphic op x := by
    cases op with
    | const b => cases b <;> simp [liftedGates]
    | _ => simp [liftedGates]

/-- Embedding false and true as zero and one commutes with all De Morgan gates. -/
def bitHom (R : Type*) [CommRing R] : Homomorphism interpretation (liftedGates R) where
  map := bitVal R
  homomorphic op x := by
    cases op with
    | const b => rfl
    | not => cases hx : x 0 <;> simp [interpretation, liftedGates, hx]
    | and | or =>
      cases hx : x 0 <;> cases hy : x 1 <;> simp [interpretation, liftedGates, hx, hy]

theorem eval_lifted_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : Circuit signature n o) (x : Fin n → R) (j : Fin o) :
    φ (c.eval (liftedGates R) x j) = c.eval (liftedGates S) (φ ∘ x) j :=
  congrFun (c.map_eval (liftedHom φ) x) j

theorem eval_lifted_bits (R : Type*) [CommRing R] (c : Circuit signature n o)
    (x : Fin n → Bool) (j : Fin o) :
    c.eval (liftedGates R) (bitPoint x) j = bitVal R (c.eval interpretation x j) :=
  (congrFun (c.map_eval (bitHom R) x) j).symm

/-- The formal polynomial of the designated output, before Boolean reduction. -/
def outputPoly (R : Type*) [CommRing R] (c : Circuit signature n 1) : MvPolynomial (Fin n) R :=
  c.eval (liftedGates _) X 0

theorem outputPoly_represents (R : Type*) [CommRing R] (c : Circuit signature n 1) :
    Represents (outputPoly R c) (fun x => c.eval interpretation x 0) := by
  intro x
  rw [outputPoly, eval_lifted_map]
  have he : (eval (bitPoint x : Fin n → R) ∘ X) = bitPoint x := funext fun _ => eval_X _
  rw [he, eval_lifted_bits]

/-- Each gate in the pair reads the same wire at both of its arguments. -/
def gatePair : Circuit signature 1 1 :=
  (Circuit.oneGate (σ := signature) .or (fun _ => (0 : Fin 1))).comp
    (Circuit.oneGate (σ := signature) .and (fun _ => (0 : Fin 1)))

/-- A chain of repeated pairs has just one incoming and one outgoing wire. -/
def flattenWire : ℕ → Circuit signature 1 1
  | 0 => Circuit.id signature 1
  | t + 1 => gatePair.comp (flattenWire t)

@[simp] theorem flattenWire_size (t : ℕ) : (flattenWire t).size = 2 * t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [flattenWire, gatePair, ih, Nat.mul_succ]

@[simp] theorem flattenWire_eval (t : ℕ) (x : Fin 1 → Bool) :
    (flattenWire t).eval interpretation x = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [flattenWire, gatePair, Circuit.eval_comp, ih, Circuit.eval_comp]
    funext j
    obtain rfl := Subsingleton.elim j 0
    simp [interpretation]

theorem flattenWire_lifted (R : Type*) [CommRing R] (t : ℕ) (x : Fin 1 → R) :
    (flattenWire t).eval (liftedGates R) x 0 = flatten t (x 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [flattenWire, gatePair, Circuit.eval_comp, Circuit.eval_comp]
    simp only [Circuit.eval_oneGate, liftedGates, ih, flatten, flattenStep, sq]

theorem outputPoly_flatten (R : Type*) [CommRing R] (t : ℕ) (c : Circuit signature n 1) :
    outputPoly R ((flattenWire t).comp c) = flatten t (outputPoly R c) := by
  rw [outputPoly, Circuit.eval_comp, flattenWire_lifted]
  rfl

/-- All Taylor coefficients of positive order below `k` can be erased at every
Boolean input for exactly `2 * Nat.clog 2 k` extra gates. -/
theorem exists_taylor_flat_circuit (R : Type*) [CommRing R] (k : ℕ)
    (c : Circuit signature n 1) :
    ∃ d : Circuit signature n 1, d.size = c.size + 2 * Nat.clog 2 k ∧
      d.eval interpretation = c.eval interpretation ∧
      ∀ (x : Fin n → Bool) (m : Fin n →₀ ℕ), 0 < m.degree → m.degree < k →
        (shift (bitPoint x : Fin n → R) (outputPoly R d)).coeff m = 0 := by
  refine ⟨(flattenWire (Nat.clog 2 k)).comp c, by simp, funext fun x => by simp, ?_⟩
  intro x m hpos hlt
  rw [outputPoly_flatten]
  exact (outputPoly_represents R c).taylor_flatten _ x m hpos
    (hlt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) k))

/-- A circuit computes the unique lifted class of a Boolean function. -/
def ComputesLift (R : Type*) [CommRing R] (k : ℕ)
    (c : Circuit signature n 1) (f : (Fin n → Bool) → Bool) : Prop :=
  Ideal.Quotient.mk ((boolIdeal (Fin n) R) ^ k) (outputPoly R c) =
    cubeSection (Fin n) R k (Ideal.Quotient.mk (boolIdeal (Fin n) R)
      (multilinearExtension (fun x => bitVal R (f x))))

variable (R : Type*) [CommRing R] {c : Circuit signature n 1} {f : (Fin n → Bool) → Bool}

/-- Appending the repeated gate pairs realizes the canonical section. -/
theorem computesLift_flatten (hk : 0 < k) (hc : c.Computes interpretation (single f)) :
    ComputesLift R k ((flattenWire (Nat.clog 2 k)).comp c) f := by
  have he : Ideal.Quotient.mk (boolIdeal (Fin n) R) (outputPoly R c) =
      Ideal.Quotient.mk (boolIdeal (Fin n) R) (multilinearExtension fun x => bitVal R (f x)) := by
    rw [Ideal.Quotient.eq, mem_boolIdeal_iff_forall_eval_bitPoint]
    intro x
    rw [map_sub, outputPoly_represents R c x]
    simp only [hc x, single_apply, eval_multilinearExtension, sub_self]
  rw [ComputesLift, outputPoly_flatten, ← he]
  exact (cubeSection_eq_flatten hk (outputPoly_represents R c).defect
    (Nat.le_pow_clog (by decide : 1 < 2) k)).symm

theorem ComputesLift.computes [Nontrivial R] (hk : 0 < k) (hc : ComputesLift R k c f) :
    c.Computes interpretation (single f) := by
  have h := congrArg (reduceCube (ι := Fin n) (R := R) hk) hc
  rw [reduceCube_mk, reduceCube_cubeSection, Ideal.Quotient.eq,
    mem_boolIdeal_iff_forall_eval_bitPoint] at h
  intro x
  have he := h x
  rw [map_sub, outputPoly_represents R c x, eval_multilinearExtension, sub_eq_zero] at he
  funext j
  obtain rfl := Subsingleton.elim j 0
  rw [single_apply]
  cases hv : c.eval interpretation x 0 <;> cases hf : f x <;> simp_all

theorem exists_computesLift (hk : 0 < k) (f : (Fin n → Bool) → Bool) :
    ∃ s : ℕ, ∃ c : Circuit signature n 1, c.size = s ∧ ComputesLift R k c f := by
  obtain ⟨c, hc⟩ := Interpretation.IsComplete.exists_computes_single (I := interpretation) f
  exact ⟨_, _, rfl, computesLift_flatten R hk hc⟩

open Classical in
/-- Minimum gate count of a De Morgan DAG realizing the canonical lifted class. -/
def liftedComplexity (hk : 0 < k) (f : (Fin n → Bool) → Bool) : ℕ :=
  Nat.find (exists_computesLift R hk f)

/-- The cost of computing the canonical lift differs from ordinary Boolean
circuit complexity by at most two gates per doubling of the order. -/
theorem liftedComplexity_bounds [Nontrivial R] (hk : 0 < k) (f : (Fin n → Bool) → Bool) :
    complexity interpretation (single f) ≤ liftedComplexity R hk f ∧
    liftedComplexity R hk f ≤ complexity interpretation (single f) + 2 * Nat.clog 2 k := by
  classical
  constructor
  · obtain ⟨c, he, hc⟩ := Nat.find_spec (exists_computesLift R hk f)
    exact (complexity_le_of_computes c (hc.computes R hk)).trans_eq he
  · obtain ⟨c, hc, hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
    exact Nat.find_min' (exists_computesLift R hk f)
      ⟨_, by rw [Circuit.size_comp, flattenWire_size, hs], computesLift_flatten R hk hc⟩

end QGCT.BooleanSemantics
