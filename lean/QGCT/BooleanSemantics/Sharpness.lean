module

public import QGCT.BooleanSemantics.BinaryDepth

/-!
# Sharpness of the logarithmic gate overhead

Over every commutative ring of characteristic zero, the canonical lift of
a nonconstant Boolean output has binary depth at least `2 * Nat.clog 2 k`.
For any coordinate projection this matches the gate-count upper bound
exactly. The proof compares two univariate paths that enter the cube from
a false vertex and a true vertex, respectively.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Polynomial Cslib Cslib.Circuits
open Cslib.Circuits.Boolean (signature interpretation)
open Cslib.BitString (boolIdeal bitVal bitPoint eval_multilinearExtension)

variable {R : Type*} [CommRing R] {n k : ℕ} {c : Circuit signature n 1}
    {f : BooleanFunction n}

theorem ComputesLift.defect (hc : ComputesLift R k c f) :
    outputPoly R c ^ 2 - outputPoly R c ∈ boolIdeal (Fin n) R ^ k := by
  have hp : Represents (Cslib.BitString.multilinearExtension fun x => bitVal R (f x)) f :=
    fun x => eval_multilinearExtension _ x
  rw [← idempotent_mk_iff, hc]
  exact (idempotent_mk_iff.mpr hp.defect).map _

/-- The Boolean ideal maps into the principal ideal of the path parameter. -/
theorem path_ideal {z : Fin n → R[X]} (x : BitString n)
    (hz : ∀ i, constantCoeff (z i) = bitVal R (x i)) :
    Ideal.map (MvPolynomial.eval₂Hom C z) (boolIdeal (Fin n) R) ≤
      Ideal.span {(X : R[X])} := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change MvPolynomial.eval₂Hom C z
    (MvPolynomial.X i ^ 2 - MvPolynomial.X i) ∈ Ideal.span {(X : R[X])}
  rw [Ideal.mem_span_singleton, X_dvd_iff, ← constantCoeff_apply]
  rw [map_sub, map_pow, MvPolynomial.eval₂Hom_X', map_sub, map_pow,
    hz i, sq, (bitVal_idempotent R (x i)).eq, sub_self]

theorem pathOutput_defect (hc : ComputesLift R k c f) {z : Fin n → R[X]} (x : BitString n)
    (hz : ∀ i, constantCoeff (z i) = bitVal R (x i)) :
    c.eval (liftedGates R[X]) z 0 ^ 2 - c.eval (liftedGates R[X]) z 0 ∈
      Ideal.span {(X : R[X])} ^ k := by
  let φ := MvPolynomial.eval₂Hom C z
  have h := Ideal.mem_map_of_mem φ hc.defect
  rw [Ideal.map_pow, map_sub, map_pow] at h
  have he : φ (outputPoly R c) = c.eval (liftedGates R[X]) z 0 := by
    have he' : φ ∘ MvPolynomial.X = z :=
      funext fun _ => MvPolynomial.eval₂Hom_X' _ _ _
    rw [outputPoly, eval_lifted_map, he']
  rw [he] at h
  exact Ideal.pow_right_mono (path_ideal x hz) k h

/-- On every path the output differs from its constant term by a multiple
of the `k`-th power of the parameter. -/
theorem ComputesLift.path_dvd_of_constant [Nontrivial R] (hk : 0 < k)
    (hc : ComputesLift R k c f) {z : Fin n → R[X]} (x : BitString n)
    (hz : ∀ i, constantCoeff (z i) = bitVal R (x i)) :
    X ^ k ∣ c.eval (liftedGates R[X]) z 0 - bitVal R[X] (f x) := by
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  apply idempotent_lift_unique (pathOutput_defect hc x hz)
  · rw [sq, (bitVal_idempotent R[X] _).eq, sub_self]
    exact Ideal.zero_mem _
  rw [Ideal.mem_span_singleton, X_dvd_iff, ← constantCoeff_apply]
  have he : constantCoeff ∘ z = bitPoint x := funext hz
  rw [map_sub, eval_lifted_map, he, eval_lifted_bits, hc.computes R hk x, single_apply]
  cases f x <;> simp

theorem ComputesLift.path_dvd [Nontrivial R] (hk : 0 < k) (hc : ComputesLift R k c f)
    (x : BitString n) : X ^ k ∣ pathOutput R c x - bitVal R[X] (f x) :=
  hc.path_dvd_of_constant hk (z := inward R ∘ x) x (fun _ => inward_constant _)

/-- Sharp binary-depth lower bound for every nonconstant lifted output.
Fan-out is unrestricted. Unary and constant gates are free for this bound. -/
theorem ComputesLift.binaryDepth_lower [CharZero R] (hk : 0 < k) (hc : ComputesLift R k c f)
    {x y : BitString n} (hx : f x = false) (hy : f y = true) :
    2 * Nat.clog 2 k ≤ binaryDepth c := by
  have h := (pathOutput_pair_depth (R := R) c x y).1
  have hx' : constantCoeff (pathOutput R c x) = 0 := by
    rw [pathOutput_constant, hc.computes R hk x, single_apply, hx]
    rfl
  have hy' : constantCoeff (pathOutput R c y) = 1 := by
    rw [pathOutput_constant, hc.computes R hk y, single_apply, hy]
    rfl
  obtain ⟨a, b, hab, ha, hb⟩ := h.forward hx' hy'
  have dx : X ^ k ∣ pathOutput R c x := by simpa [hx] using hc.path_dvd hk x
  have dy : X ^ k ∣ 1 - pathOutput R c y := by
    rw [← neg_sub, dvd_neg]
    simpa [hy] using hc.path_dvd hk y
  rw [two_mul]
  exact (Nat.add_le_add (ha.clog_le dx) (hb.clog_le dy)).trans hab

/-- The depth bound also applies to total gate count in a shared DAG. -/
theorem ComputesLift.size_lower [CharZero R] (hk : 0 < k) (hc : ComputesLift R k c f)
    {x y : BitString n} (hx : f x = false) (hy : f y = true) :
    2 * Nat.clog 2 k ≤ c.size :=
  (hc.binaryDepth_lower hk hx hy).trans (pathOutput_pair_depth (R := R) c x y).2

theorem liftedComplexity_lower (R : Type*) [CommRing R] [CharZero R] (hk : 0 < k)
    {x y : BitString n} (hx : f x = false) (hy : f y = true) :
    2 * Nat.clog 2 k ≤ liftedComplexity R hk f := by
  classical
  obtain ⟨c, he, hc⟩ := Nat.find_spec (exists_computesLift R hk f)
  exact (hc.size_lower hk hx hy).trans_eq he

/-- The added gate cost in `liftedComplexity_bounds` is attained by every
projection, which has ordinary Boolean gate cost zero. -/
theorem liftedComplexity_projection (R : Type*) [CommRing R] [CharZero R]
    (hk : 0 < k) (i : Fin n) :
    liftedComplexity R hk (fun x => x i) = 2 * Nat.clog 2 k := by
  apply le_antisymm
  · have hc : (Circuit.wiring signature (fun _ : Fin 1 => i)).Computes interpretation
        (single (fun x => x i)) := fun _ => rfl
    refine (liftedComplexity_bounds R hk _).2.trans ?_
    have h := complexity_le_of_computes _ hc
    rw [Circuit.size_wiring] at h
    omega
  · exact liftedComplexity_lower R hk (x := fun _ => false) (y := fun _ => true) rfl rfl

end QGCT.BooleanSemantics
