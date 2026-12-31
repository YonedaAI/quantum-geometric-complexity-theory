module

public import QGCT.Uniform.Arithmetic
public import QGCT.Uniform.WebMeasurement
public import QGCT.TensorPricing.GraphTransfer

/-!
# Uniform structural transfer

Readouts may vary independently from word to word. Their closed
convex combinations are allowed, even with no effectiveness condition
on the mixing rule. The conclusion concerns essential norms. It does
not assert efficient evaluation of any of the readouts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open FiniteField QGCT.Langlands QGCT.Langlands.Arithmetic
open QGCT.TensorPricing QGCT.Quantum QGCT.Phase
open scoped Classical Topology

namespace QGCT.Uniform

/-- An observation at a single verifier fiber. -/
inductive Observation {W : Type} [Fintype W] (f : W → Bool) : ℝ → Prop where
  | active : Observation f (born (fun u : Fiber.Active f => u.isSome))
  | conditional : Observation f (born (Fiber.clicks f) / born (Fiber.keep f))
  | degree {d : ℕ} : IsLeast (Fiber.degrees f) d →
      Observation f (1 - 1 / ((d:ℝ) - 1))
  | bond {b : ℝ} : IsLeast (networkPrices (0:ℝ) 1 (Fiber.carrier f)) b →
      Observation f (1 - Real.exp (-(b * Real.log 2)))
  | web {E : Type} [PseudoMetricSpace E] (A : Sites E) (K : Type) [Field K]
      {t : ℕ} : 0 < t → Observation f (A.response K (Fiber.carrier f).rank t)
  | global {F : Type} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
      {e : ℕ} [NeZero e] {H : Subgroup (Gal(Extension F p e / F))}
      [Fintype (Gal(Extension F p e / F) ⧸ H)] [DecidableEq (Gal(Extension F p e / F) ⧸ H)]
      (h : 2 ∣ Nat.card H) (s : CosetSection H) :
      Observation f (Fiber.recover 1 (‖Fiber.first h s f‖ / Nat.card F))
  | atPlace {F : Type} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
      {e : ℕ} [NeZero e] {H : Subgroup (Gal(Extension F p e / F))}
      [Fintype (Gal(Extension F p e / F) ⧸ H)] [DecidableEq (Gal(Extension F p e / F) ⧸ H)]
      (h : 2 ∣ Nat.card H) (s : CosetSection H) (Q : Place F) :
      Odd (Arithmetic.degree Q / Nat.gcd H.index (Arithmetic.degree Q)) →
      Observation f (Fiber.recover (Nat.gcd H.index (Arithmetic.degree Q))
        (Fiber.localSize h s f Q))
  | mix {a b p : ℝ} : Observation f a → Observation f b → 0 ≤ p → p ≤ 1 →
      Observation f (p*a+(1-p)*b)
  | limit {a : ℝ} {u : ℕ → ℝ} : (∀ i, Observation f (u i)) →
      Tendsto u atTop (𝓝 a) → Observation f a

theorem exists_bond {W : Type} [Fintype W] (f : W → Bool) :
    IsLeast (networkPrices (0:ℝ) 1 (Fiber.carrier f)) (bits (Phase.count f + 1)) := by
  rw [← Fiber.price]
  exact optimal_networkPrice _ _ _

theorem Observation.bounds {D : Description} {x : Word} {r : ℝ}
    (h : Observation (D.copies x) r) :
    D.signal.reading.value x ≤ r ∧ r ≤ (detect D.language).value x := by
  have hs := calibrated_signal D x
  induction h with
  | active =>
    rw [Fiber.probability,← D.signal_copies]
    exact hs
  | conditional =>
    rw [Fiber.conditioned,← D.signal_copies]
    exact hs
  | degree hd =>
    rw [hd.unique (Fiber.degree _),show ((Phase.count (D.copies x)+2:ℕ):ℝ)-1 =
      (labels D x:ℝ) by rw [labels,Fiber.rank]; push_cast; ring,← signal_rank]
    exact hs
  | bond hb =>
    have hp : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    rw [hb.unique (exists_bond _),bits,div_mul_cancel₀ _ hp,Real.exp_neg,
      Real.exp_log (by positivity),← one_div,← Fiber.rank]
    exact (signal_rank D x) ▸ hs
  | @web E _ A K _ t ht =>
    exact geometric_calibrated A K D (fun _ => t) (fun _ => ht) x
  | global h s =>
    rw [Fiber.recover_global,← D.signal_copies]
    exact hs
  | atPlace h s Q hQ =>
    rw [Fiber.recover_local h s _ Q hQ,← D.signal_copies]
    exact hs
  | mix _ _ hp hp' ha hb =>
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left ha.1 hp,
        mul_le_mul_of_nonneg_left hb.1 (sub_nonneg.mpr hp')]
    · nlinarith only [mul_le_mul_of_nonneg_left ha.2 hp,
        mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.mpr hp')]
  | limit _ ht ih =>
    exact ⟨ge_of_tendsto' ht fun i => (ih i).1,le_of_tendsto' ht fun i => (ih i).2⟩

def Observed (D : Description) (v : Reading) :=
  ∀ x, Observation (D.copies x) (v.value x)

theorem observed_signal (D : Description) : Observed D D.signal.reading := by
  intro x
  rw [D.signal_copies,← Fiber.probability]
  exact .active

theorem Observed.calibration {D : Description} {v : Reading} (h : Observed D v) :
    Calibrated D v := fun x => (h x).bounds

/-- A single complete verifier works for every choice of measurements. -/
theorem uniform_transfer (C : Cycle) (v : Reading) (hv : Observed C.verifier v)
    (U : Universal) :
    (∀ T : Operator, essential (v.bracket T) = essential (Cone.bracket C.verifier.language T)) ∧
    ((P encBits ≠ NP encBits) ↔ essential (v.commutator U.pair) = 1) ∧
    ((P encBits ≠ NP encBits) ↔ ∃ S : Quiet, essential (v.commutator S.pair) = 1) ∧
    (IsCompactOperator (v.commutator U.pair) ↔
      ∀ R : Ratio, IsCompactOperator (R.reading.commutator U.pair)) := by
  have h := hv.calibration
  refine ⟨h.transfer,C.transfer h U,C.computable_transfer h,?_⟩
  rw [← C.covers_all,compact_iff,compact_iff,h.swap,← (calibrated_signal C.verifier).swap]
  rfl

end QGCT.Uniform
