module

public import QGCT.GeometricComplexity.CopyStabilizer
public import QGCT.GeometricComplexity.JointMoments

/-!
# Recognizing Boolean projector families from traces

For the family of diagonal projectors attached to Boolean signatures, the
trace of any word counts a positive intersection. In characteristic zero,
words through order `k` determine the entire simultaneous GL orbit whenever
the dimension is less than `2 ^ k`. The change of basis can moreover be
chosen to preserve the copying tensor. No number-theoretic hypotheses are
involved.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.GeometricComplexity

variable {X L R : Type*} [Fintype X] [DecidableEq X]

/-- An ordered matrix product. Repetitions of the same label are permitted. -/
def wordOperator [Semiring R] (A : L → Matrix X X R) (w : List L) : Matrix X X R :=
  (w.map A).prod

@[simp] theorem wordOperator_nil [Semiring R] (A : L → Matrix X X R) : wordOperator A [] = 1 :=
  rfl

@[simp] theorem wordOperator_cons [Semiring R] (A : L → Matrix X X R) (l : L) (w : List L) :
    wordOperator A (l :: w) = A l * wordOperator A w := rfl

/-- All matrix-product traces through the specified word length agree. -/
def TracesAgreeThrough [Semiring R] (k : ℕ) (A B : L → Matrix X X R) : Prop :=
  ∀ w : List L, w.length ≤ k → (wordOperator A w).trace = (wordOperator B w).trace

/-- One change of basis intertwines every labelled operator. -/
def Intertwines [Semiring R] (u : GL X R) (A B : L → Matrix X X R) : Prop :=
  ∀ l, u.val * A l = B l * u.val

/-- Joint transport of fanout and a labelled family of endomorphisms. -/
def CopyConjugate [Semiring R] (A B : L → Matrix X X R) : Prop :=
  ∃ u : GL X R, PreservesCopy u.val ∧ Intertwines u A B

theorem Intertwines.word [Semiring R] {u : GL X R} {A B : L → Matrix X X R}
    (h : Intertwines u A B) (w : List L) :
    u.val * wordOperator A w = wordOperator B w * u.val := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [wordOperator_cons, wordOperator_cons, ← Matrix.mul_assoc, h l,
      Matrix.mul_assoc, ih, Matrix.mul_assoc]

theorem Intertwines.trace_word [CommSemiring R] {u : GL X R} {A B : L → Matrix X X R}
    (h : Intertwines u A B) (w : List L) :
    (wordOperator A w).trace = (wordOperator B w).trace := by
  rw [← Matrix.trace_units_conj u (wordOperator A w), h.word, Matrix.mul_assoc,
    Units.mul_inv, Matrix.mul_one]

theorem CopyConjugate.tracesAgreeThrough [CommSemiring R] {A B : L → Matrix X X R}
    (h : CopyConjugate A B) (k : ℕ) : TracesAgreeThrough k A B := by
  obtain ⟨_, _, hu⟩ := h
  exact fun w _ => hu.trace_word w

/-- The operator for label `l` retains exactly the basis vectors satisfying it. -/
def projectors (R : Type*) [Zero R] [One R] (f : X → L → Bool) (l : L) :
    Matrix X X R :=
  diagonal fun x => if f x l then 1 else 0

theorem projectors_idempotent [Semiring R] (f : X → L → Bool) (l : L) :
    projectors R f l * projectors R f l = projectors R f l := by
  rw [projectors, diagonal_mul_diagonal]
  congr 1
  funext x
  cases f x l <;> simp

theorem projectors_commute [Semiring R] (f : X → L → Bool) (l j : L) :
    Commute (projectors R f l) (projectors R f j) := by
  unfold Commute SemiconjBy projectors
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext x
  cases f x l <;> simp

theorem wordOperator_projectors [Semiring R] [DecidableEq L] (f : X → L → Bool)
    (w : List L) :
    wordOperator (projectors R f) w =
      diagonal fun x => if ∀ l ∈ w.toFinset, f x l = true then 1 else 0 := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [wordOperator_cons, ih, projectors, diagonal_mul_diagonal]
    congr 1
    funext x
    cases h : f x l <;> simp [h]

theorem trace_word_projectors [Semiring R] [DecidableEq L] (f : X → L → Bool)
    (w : List L) :
    (wordOperator (projectors R f) w).trace = (jointCount f univ w.toFinset : R) := by
  rw [wordOperator_projectors, trace_diagonal, jointCount, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  split <;> simp

theorem intertwines_of_perm [Semiring R] (f g : X → L → Bool) (σ : Equiv.Perm X)
    (hσ : ∀ x, f x = g (σ x)) :
    Intertwines (basisPerm R σ) (projectors R f) (projectors R g) := by
  intro l
  ext i j
  rw [basisPerm_val, projectors, projectors, mul_diagonal, diagonal_mul]
  by_cases h : i = σ j
  · subst i
    simp [hσ j]
  · simp [h]

theorem intertwines_basisPerm_iff [Semiring R] [Nontrivial R] (f g : X → L → Bool)
    (σ : Equiv.Perm X) :
    Intertwines (basisPerm R σ) (projectors R f) (projectors R g) ↔ ∀ x, f x = g (σ x) := by
  refine ⟨fun h x => ?_, intertwines_of_perm f g σ⟩
  funext l
  have he := congrArg (fun A : Matrix X X R => A (σ x) x) (h l)
  simp only [basisPerm_val, projectors, mul_diagonal, diagonal_mul, basisMap_apply, ite_true,
    one_mul, mul_one] at he
  cases hf : f x l <;> cases hg : g (σ x) l <;> simp_all

/-- The copy-preserving orbit relation is exactly simultaneous permutation of
the rows of the Boolean signature table. -/
theorem copyConjugate_projectors_iff [Semiring R] [IsDomain R] (f g : X → L → Bool) :
    CopyConjugate (projectors R f) (projectors R g) ↔
      ∃ σ : Equiv.Perm X, ∀ x, f x = g (σ x) := by
  constructor
  · rintro ⟨u, hu, hi⟩
    obtain ⟨σ, rfl, _⟩ := (preservesCopy_iff_basisPerm u).mp hu
    exact ⟨σ, (intertwines_basisPerm_iff f g σ).mp hi⟩
  · rintro ⟨σ, he⟩
    exact ⟨basisPerm R σ, preservesCopy_basisMap σ, intertwines_of_perm f g σ he⟩

/-- In characteristic zero, traces read as exact natural-number counts. -/
theorem tracesAgreeThrough_projectors_iff [Semiring R] [CharZero R]
    (f g : X → L → Bool) (k : ℕ) :
    TracesAgreeThrough k (projectors R f) (projectors R g) ↔
      ∀ S : Finset L, S.card ≤ k → jointCount f univ S = jointCount g univ S := by
  classical
  constructor
  · intro h S hS
    have he := h S.toList (by simpa)
    rw [trace_word_projectors, trace_word_projectors, toList_toFinset] at he
    exact Nat.cast_injective (R := R) he
  · intro h w hw
    rw [trace_word_projectors, trace_word_projectors,
      h _ (le_trans w.toFinset_card_le hw)]

/-- Short traces recover a single permutation matching *all* labels. -/
theorem exists_perm_of_short_traces [Semiring R] [CharZero R]
    (f g : X → L → Bool) (k : ℕ) (hsize : Fintype.card X < 2 ^ k)
    (h : TracesAgreeThrough k (projectors R f) (projectors R g)) :
    ∃ σ : Equiv.Perm X, ∀ x, f x = g (σ x) :=
  exists_equiv_of_jointCount_eq f g k hsize
    ((tracesAgreeThrough_projectors_iff f g k).mp h)

/-- Recognition with fanout. The converse direction holds even without
the dimension bound or characteristic-zero assumption. -/
theorem short_traces_iff_copyConjugate [CommSemiring R] [CharZero R]
    (f g : X → L → Bool) (k : ℕ) (hsize : Fintype.card X < 2 ^ k) :
    TracesAgreeThrough k (projectors R f) (projectors R g) ↔
      CopyConjugate (projectors R f) (projectors R g) := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exists_perm_of_short_traces f g k hsize h
    exact ⟨basisPerm R σ, preservesCopy_basisMap σ, intertwines_of_perm f g σ hσ⟩
  · exact fun h => h.tracesAgreeThrough k

/-- For Boolean diagonal projectors, adding the fixed copy tensor leaves the
simultaneous GL orbit equivalence unchanged in characteristic zero. -/
theorem simultaneous_iff_copyConjugate [CommSemiring R] [CharZero R]
    (f g : X → L → Bool) :
    (∃ u : GL X R, Intertwines u (projectors R f) (projectors R g)) ↔
      CopyConjugate (projectors R f) (projectors R g) := by
  constructor
  · rintro ⟨u, h⟩
    have hs : Fintype.card X < 2 ^ Fintype.card X := Nat.lt_two_pow_self
    exact (short_traces_iff_copyConjugate f g _ hs).mp (fun w _ => h.trace_word w)
  · rintro ⟨u, _, h⟩
    exact ⟨u, h⟩

end QGCT.GeometricComplexity
