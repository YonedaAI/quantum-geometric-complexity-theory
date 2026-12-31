module

public import QGCT.Langlands.ArithmeticComparison

/-!
# A failure of recognition after tensor induction

At even index and subgroup order divisible by four, take the two
subgroup generator matrices with diagonals `(1,-1)` and `(i,-i)`.
Their squares have different traces. Nevertheless the induced powers
have equal traces at every degree. The induced representations differ
as homomorphisms in the labeled basis but are conjugate. Their local
determinants and global Euler products agree. The degree-eight
constant extension realizes the example at index two.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix FiniteField PowerSeries
open scoped PowerSeries.WithPiTopology

namespace QGCT.Langlands.Arithmetic

def signs : GL Bool ℂ := phaseUnit id

theorem signs_four : signs ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, signs, phaseUnit_sq, one_pow]

theorem rotated_signs_four : (Complex.I • signs.val) ^ 4 = 1 := by
  rw [smul_pow, ← Units.val_pow_eq_pow_val, signs_four, Complex.I_pow_four,
    one_smul, Units.val_one]

def rotatedSigns : GL Bool ℂ :=
  Units.ofPowEqOne (Complex.I • signs.val) 4 rotated_signs_four (by decide)

theorem rotatedSigns_four : rotatedSigns ^ 4 = 1 := Units.pow_ofPowEqOne _ _

theorem signs_trace (j : ℕ) : (signs ^ j).val.trace = (-1 : ℂ) ^ j + 1 := by
  rw [Units.val_pow_eq_pow_val, signs, phaseUnit_val, Phase.matrix, Matrix.diagonal_pow,
    Matrix.trace_diagonal, Fintype.sum_bool]
  simp

theorem rotatedSigns_trace (j : ℕ) :
    (rotatedSigns ^ j).val.trace = Complex.I ^ j * (signs ^ j).val.trace := by
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, show rotatedSigns.val =
    Complex.I • signs.val from rfl, smul_pow, Matrix.trace_smul, smul_eq_mul]

theorem signs_not_conjugate : ¬ IsConj signs rotatedSigns := by
  intro h
  have he := (isConj_iff_traces (by decide) signs_four rotatedSigns_four).mp h 2 (by decide)
  rw [rotatedSigns_trace, signs_trace, Complex.I_sq] at he
  norm_num at he

/-- If the return exponent is odd the traces vanish. Otherwise an even
number of cycles removes the relative sign. -/
theorem powered_signs_trace {r : ℕ} (hr : 2 ∣ r) (j : ℕ) :
    (signs ^ (j / Nat.gcd r j)).val.trace ^ Nat.gcd r j =
      (rotatedSigns ^ (j / Nat.gcd r j)).val.trace ^ Nat.gcd r j := by
  rw [rotatedSigns_trace]
  rcases Nat.even_or_odd (j / Nat.gcd r j) with he | ho
  · have ht := even_iff_two_dvd.mp he
    have hj := ht.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r j))
    have h4 : 4 ∣ j / Nat.gcd r j * Nat.gcd r j := Nat.mul_dvd_mul ht (Nat.dvd_gcd hr hj)
    obtain ⟨n,hn⟩ := h4
    rw [mul_pow, ← pow_mul, hn, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  · rw [signs_trace, ho.neg_one_pow, neg_add_cancel, mul_zero]

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (m : ℕ) [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}

/-- Realize a generator matrix as a parameter of the subgroup itself. -/
def returnParameter {W : Type*} [Fintype W] [DecidableEq W] (A : GL W ℂ)
    (ha : A ^ Nat.card H = 1) : H →* GL W ℂ :=
  monoidHomOfForallMemZpowers (returnFrob_generates k p m) (g' := A)
    (by rw [returnFrob_order]; exact orderOf_dvd_of_pow_eq_one ha)

@[simp] theorem returnParameter_apply {W : Type*} [Fintype W] [DecidableEq W] (A : GL W ℂ)
    (ha : A ^ Nat.card H = 1) :
    returnParameter k p m (H := H) A ha (returnFrob k p m H) = A :=
  monoidHomOfForallMemZpowers_apply_gen _ _

theorem exists_sameReturnTraces_not_conjugate (hr : 2 ∣ H.index) (hn : 4 ∣ Nat.card H) :
    ∃ ρ σ : H →* GL Bool ℂ,
      ρ (returnFrob k p m H) = signs ∧ σ (returnFrob k p m H) = rotatedSigns ∧
      (¬ ∃ U : GL Bool ℂ, ∀ g, U * ρ g * U⁻¹ = σ g) ∧ sameReturnTraces k p m ρ σ := by
  have h4 (A : GL Bool ℂ) (ha : A ^ 4 = 1) : A ^ Nat.card H = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one ha).trans hn)
  refine ⟨returnParameter k p m signs (h4 signs signs_four),
    returnParameter k p m rotatedSigns (h4 rotatedSigns rotatedSigns_four),
    returnParameter_apply _ _ _ _ _, returnParameter_apply _ _ _ _ _, ?_, ?_⟩
  · rw [subgroup_conjugate_iff, returnParameter_apply, returnParameter_apply]
    exact signs_not_conjugate
  · intro j _
    rw [returnParameter_apply, returnParameter_apply]
    exact powered_signs_trace hr j

variable [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]

/-- The distinct notions of comparison in the example. -/
structure InductionCollision (s t : CosetSection H) (ρ σ : H →* GL Bool ℂ) : Prop where
  source_ne : ¬ ∃ U : GL Bool ℂ, ∀ g, U * ρ g * U⁻¹ = σ g
  induced_ne : s.induce ρ ≠ t.induce σ
  induced_conjugate : ∃ U : GL ((Gal(Extension k p m / k) ⧸ H) → Bool) ℂ,
    ∀ g, U * s.induce ρ g * U⁻¹ = t.induce σ g
  local_eq : ∀ P : Place k, inverseFactor (s.induce ρ (localFrob k p m P)).val (degree P) =
    inverseFactor (t.induce σ (localFrob k p m P)).val (degree P)
  global_eq : affineL (Nat.card k) (s.induce ρ (frob k p m)).val =
    affineL (Nat.card k) (t.induce σ (frob k p m)).val
  product_eq : (∏' P : Place k, (inverseFactor (s.induce ρ (localFrob k p m P)).val (degree P))⁻¹) =
    (∏' P : Place k, (inverseFactor (t.induce σ (localFrob k p m P)).val (degree P))⁻¹)

/-- One pair works for every choice of the two sections. -/
theorem exists_induction_collision (hr : 2 ∣ H.index) (hn : 4 ∣ Nat.card H) :
    ∃ ρ σ : H →* GL Bool ℂ, ∀ s t : CosetSection H, InductionCollision k p m s t ρ σ := by
  obtain ⟨ρ,σ,_,_,h,htr⟩ := exists_sameReturnTraces_not_conjugate k p m hr hn
  refine ⟨ρ,σ,fun s t => ⟨h, ?_, (induce_conjugate_iff k p m s t ρ σ).mpr htr,
    (induce_local_iff k p m s t ρ σ).mpr htr, (affineL_induce_eq_iff k p m s t ρ σ).mpr htr,
    (induce_euler_product_iff k p m s t ρ σ).mpr htr⟩⟩
  intro he
  have heq := equal_of_induce_generator (frob_generates k p m) s t ρ σ
    (DFunLike.congr_fun he _)
  exact h ⟨1, fun g => by rw [heq, one_mul, inv_one, mul_one]⟩

/-- In the degree-eight constant extension use the subgroup of squares. -/
def quarticSubgroup : Subgroup (Gal(Extension k p 8 / k)) :=
  Subgroup.zpowers (frob k p 8 ^ 2)

theorem quarticSubgroup_card : Nat.card (quarticSubgroup k p) = 4 := by
  rw [quarticSubgroup, Nat.card_zpowers, orderOf_pow, frob_order]
  decide

theorem quarticSubgroup_index : (quarticSubgroup k p).index = 2 := by
  have he := index_mul_card k p 8 (quarticSubgroup k p)
  rw [quarticSubgroup_card] at he
  omega

open scoped Classical in
theorem degree_eight_collision :
    let H₈ := quarticSubgroup k p
    letI : Fintype (Gal(Extension k p 8 / k) ⧸ H₈) := Fintype.ofFinite _
    ∃ ρ σ : H₈ →* GL Bool ℂ, ∀ s t : CosetSection H₈,
      InductionCollision k p 8 s t ρ σ := by
  intro H₈
  let : Fintype (Gal(Extension k p 8 / k) ⧸ H₈) := Fintype.ofFinite _
  apply exists_induction_collision
  · change 2 ∣ (quarticSubgroup k p).index
    rw [quarticSubgroup_index]
  · change 4 ∣ Nat.card (quarticSubgroup k p)
    rw [quarticSubgroup_card]

end QGCT.Langlands.Arithmetic
