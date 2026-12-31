module

public import QGCT.Langlands.TensorRecognition
public import QGCT.Langlands.ArithmeticVerifier
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Walsh characters of labeled verifier wires

The product of the signs on any marked set is itself the phase of a
Boolean function. Its trace is a Walsh coefficient of the empirical
distribution of rows. Inversion on a finite set of labels recovers
the count of every marked pattern, including patterns with zeroes.
The entire label set may be infinite.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity

namespace QGCT.Langlands.Arithmetic

variable {W L : Type*}

def phaseSign (b : Bool) : ℂ := if b then -1 else 1

theorem phaseSign_xor (a b : Bool) : phaseSign (a ^^ b) = phaseSign a * phaseSign b := by
  cases a <;> cases b <;> simp [phaseSign]

theorem phaseSign_sq (a : Bool) : phaseSign a ^ 2 = 1 := by
  cases a <;> simp [phaseSign]

/-- Walsh character indexed by a finite set of named wires. -/
def walsh (x : L → Bool) (S : Finset L) : ℂ := ∏ i ∈ S, phaseSign (x i)

theorem walsh_sq (x : L → Bool) (S : Finset L) : walsh x S ^ 2 = 1 := by
  rw [walsh, ← Finset.prod_pow]
  exact prod_eq_one fun _ _ => phaseSign_sq _

/-- Boolean predicate whose phase multiplies the signs of the marked wires. -/
def parityProbe (f : W → L → Bool) (S : Finset L) (w : W) : Bool :=
  decide (walsh (f w) S = -1)

@[simp] theorem phaseSign_parityProbe (f : W → L → Bool) (S : Finset L) (w : W) :
    phaseSign (parityProbe f S w) = walsh (f w) S := by
  rcases sq_eq_one_iff.mp (walsh_sq (f w) S) with h | h <;>
    norm_num [parityProbe, phaseSign, h]

theorem parityProbe_word [DecidableEq W] [Fintype W] [DecidableEq L]
    (f : W → L → Bool) (w : List L) (hw : w.Nodup) :
    Phase.matrix (parityProbe f w.toFinset) =
      wordOperator (fun i => Phase.matrix (fun x => f x i)) w := by
  have hh (S : Finset L) : Phase.matrix (parityProbe f S) =
      diagonal fun x => walsh (f x) S := by
    apply congrArg Matrix.diagonal
    exact funext (phaseSign_parityProbe f S)
  induction w with
  | nil =>
    rw [hh, wordOperator_nil]
    simp [walsh]
  | cons i w ih =>
    rw [List.nodup_cons] at hw
    rw [wordOperator_cons, ← ih hw.2, hh, hh, Phase.matrix, Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext x
    rw [List.toFinset_cons, walsh, Finset.prod_insert (by simpa using hw.1)]
    rfl

/-- Orthogonality on one finite set of coordinates. -/
theorem walsh_orthogonality (x y : L → Bool) (S : Finset L) :
    ∑ T ∈ S.powerset, walsh x T * walsh y T =
      if ∀ i ∈ S, x i = y i then (2 : ℂ) ^ S.card else 0 := by
  have he (i : L) : 1 + phaseSign (x i) * phaseSign (y i) =
      if x i = y i then (2 : ℂ) else 0 := by
    cases hx : x i <;> cases hy : y i <;> norm_num [phaseSign]
  simp only [walsh, ← prod_mul_distrib, ← prod_one_add, he, prod_ite_zero, prod_const]

/-- The unnormalized character of the empirical distribution on the sample. -/
def walshMoment (f : W → L → Bool) (U : Finset W) (S : Finset L) : ℂ :=
  ∑ x ∈ U, walsh (f x) S

theorem trace_parityProbe [DecidableEq W] [Fintype W] (f : W → L → Bool) (S : Finset L) :
    (Phase.matrix (parityProbe f S)).trace = walshMoment f univ S := by
  rw [Phase.matrix, Matrix.trace_diagonal, walshMoment]
  exact sum_congr rfl fun w _ => phaseSign_parityProbe f S w

/-- Exact finite inversion, with the sample allowed to be empty. -/
theorem walsh_inversion (f : W → L → Bool) (U : Finset W) (S : Finset L) (b : L → Bool) :
    ∑ T ∈ S.powerset, walshMoment f U T * walsh b T =
      (2 : ℂ) ^ S.card * (U.filter fun x => ∀ i ∈ S, f x i = b i).card := by
  simp only [walshMoment, Finset.sum_mul]
  rw [sum_comm, ← Finset.sum_boole, Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [walsh_orthogonality]
  split <;> simp

theorem pattern_eq_of_walsh {Y : Type*} (f : W → L → Bool) (g : Y → L → Bool)
    (U : Finset W) (V : Finset Y) (S : Finset L)
    (h : ∀ T ⊆ S, walshMoment f U T = walshMoment g V T) (b : L → Bool) :
    (U.filter fun x => ∀ i ∈ S, f x i = b i).card =
      (V.filter fun y => ∀ i ∈ S, g y i = b i).card := by
  apply Nat.cast_injective (R := ℂ)
  apply mul_left_cancel₀ (pow_ne_zero S.card (by norm_num : (2 : ℂ) ≠ 0))
  rw [← walsh_inversion, ← walsh_inversion]
  exact sum_congr rfl fun T hT => congrArg (· * _) (h T (mem_powerset.mp hT))

/-- For each set of at most `d` wires there is a permutation matching
the marked rows. Different sets may use different permutations. -/
def MarkedMatch (f g : W → L → Bool) (d : ℕ) : Prop :=
  ∀ S : Finset L, S.card ≤ d → ∃ e : Equiv.Perm W, ∀ x, ∀ i ∈ S, f x i = g (e x) i

private theorem jointCount_on_marks [DecidableEq L] (f : W → L → Bool)
    (U : Finset W) (S : Finset L) (T : Finset S) :
    jointCount (fun x (i : S) => f x i.val) U T =
      jointCount f U (T.image Subtype.val) := by
  classical
  unfold jointCount
  congr 1
  ext x
  simp only [mem_filter, Finset.forall_mem_image]

variable [Fintype W]

theorem markedMatch_of_jointCount (f g : W → L → Bool) (d : ℕ)
    (h : ∀ S : Finset L, S.card ≤ d → jointCount f univ S = jointCount g univ S) :
    MarkedMatch f g d := by
  classical
  intro S hS
  obtain ⟨e,he⟩ := exists_equiv_of_jointCount_eq
    (fun x (i : S) => f x i.val) (fun x (i : S) => g x i.val)
    (Fintype.card W) Nat.lt_two_pow_self (fun T _ => by
      rw [jointCount_on_marks, jointCount_on_marks]
      refine h _ ((card_le_card ?_).trans hS)
      exact image_subset_iff.mpr fun i _ => i.property)
  exact ⟨e, fun x i hi => congrFun (he x) ⟨i,hi⟩⟩

theorem MarkedMatch.walsh_eq {f g : W → L → Bool} {d : ℕ} (h : MarkedMatch f g d)
    (S : Finset L) (hS : S.card ≤ d) : walshMoment f univ S = walshMoment g univ S := by
  obtain ⟨e,he⟩ := h S hS
  exact Fintype.sum_equiv e _ _ fun x => prod_congr rfl fun i hi => congrArg phaseSign (he x i hi)

theorem walshAgreement_iff_jointCount (f g : W → L → Bool) (d : ℕ) :
    (∀ S : Finset L, S.card ≤ d → walshMoment f univ S = walshMoment g univ S) ↔
    ∀ S : Finset L, S.card ≤ d → jointCount f univ S = jointCount g univ S := by
  constructor
  · intro h S hS
    exact pattern_eq_of_walsh f g univ univ S
      (fun T hT => h T ((card_le_card hT).trans hS)) (fun _ => true)
  · exact fun h => (markedMatch_of_jointCount f g d h).walsh_eq

theorem walshAgreement_iff_markedMatch (f g : W → L → Bool) (d : ℕ) :
    (∀ S : Finset L, S.card ≤ d → walshMoment f univ S = walshMoment g univ S) ↔
    MarkedMatch f g d :=
  ⟨fun h => markedMatch_of_jointCount f g d ((walshAgreement_iff_jointCount f g d).mp h),
    fun h => h.walsh_eq⟩

theorem walshAgreement_iff_boundedCycle [DecidableEq W] (f g : W → L → Bool) (d : ℕ) :
    (∀ S : Finset L, S.card ≤ d → walshMoment f univ S = walshMoment g univ S) ↔
    BoundedCycleAgreement d (projectors ℂ f) (projectors ℂ g) := by
  rw [boundedCycleAgreement_iff, tracesAgreeThrough_projectors_iff, walshAgreement_iff_jointCount]

end QGCT.Langlands.Arithmetic
