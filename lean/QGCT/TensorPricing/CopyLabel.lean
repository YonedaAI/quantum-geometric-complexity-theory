module

public import QGCT.TensorPricing.CopyDeterministic

/-!
# Sending one deterministic label in an arbitrary context

Alice has a marked classical input `i` and an auxiliary index `x`.
Bob has an auxiliary index `y`. Alice retains `f i` and sends `h i`.
Taking `f = id` makes this a copy operation. Taking `f` constant discards
the original label. The same sharp image-size formula holds in either case.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.TensorPricing

universe u

variable {K : Type*} [Field K] {A : Type u} {C H X Y : Type*}
    [Fintype A] [DecidableEq C] [DecidableEq H]

/-- A one-way transformation has no marked input at Bob's end. -/
def oneWayProcess (K : Type*) [Field K] (f : A → C) (h : A → H) :
    Matrix (C × A) (H × Unit) K :=
  deterministicProcess K (fun a _ => f a) (fun a _ => h a)

/-- The one-way process acting on a possibly correlated auxiliary matrix. -/
def sendLabel (f : A → C) (h : A → H) (M : Matrix (A × X) Y K) :
    Matrix (C × X) (H × Y) K :=
  applyProcess (oneWayProcess K f h) (M.submatrix id Prod.snd)

theorem sendLabel_apply (f : A → C) (h : A → H) (M : Matrix (A × X) Y K)
    (c : C) (x : X) (b : H) (y : Y) :
    sendLabel f h M (c,x) (b,y) =
      ∑ i, if c = f i ∧ b = h i then M (i,x) y else 0 := by
  simp [sendLabel, oneWayProcess, deterministicProcess, applyProcess,
    Fintype.sum_prod_type, ite_mul]

/-- A copy keeps the entire original index available at the sending site. -/
def copyLabel [DecidableEq A] (h : A → H) (M : Matrix (A × X) Y K) :
    Matrix (A × X) (H × Y) K :=
  sendLabel id h M

@[simp] theorem copyLabel_apply [DecidableEq A] (h : A → H) (M : Matrix (A × X) Y K)
    (a : A) (x : X) (b : H) (y : Y) :
    copyLabel h M (a,x) (b,y) = if b = h a then M (a,x) y else 0 := by
  rw [copyLabel, sendLabel_apply, sum_eq_single a]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

variable [Fintype H]

theorem oneWayProcess_rank (f : A → C) (h : A → H) :
    (oneWayProcess K f h).rank = Fintype.card (Set.range h) := by
  let e := (Equiv.prodUnique C Unit).symm.prodCongr (Equiv.refl A)
  let d := (Equiv.prodUnique H Unit).symm.prodCongr (Equiv.refl Unit)
  have he : oneWayProcess K f h =
      (exchangeProcess K f h (id : Unit → Unit) id).submatrix e d := by
    ext i j
    simp [oneWayProcess, exchangeProcess, deterministicProcess, e, d]
  have hc : Fintype.card (Set.range (id : Unit → Unit)) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨(), (), rfl⟩, fun _ => Subsingleton.elim _ _⟩
  rw [he, Matrix.rank_submatrix, exchange_rank, hc, Nat.mul_one]

variable [Fintype C]

theorem sendLabel_rank_le [Fintype X] [Fintype Y] (f : A → C) (h : A → H)
    (M : Matrix (A × X) Y K) :
    (sendLabel f h M).rank ≤ Fintype.card (Set.range h) * M.rank := by
  have hu := rank_applyProcess_le (oneWayProcess K f h)
    (M.submatrix (Equiv.refl (A × X)) (Equiv.uniqueProd Y Unit))
  rw [oneWayProcess_rank, Matrix.rank_submatrix] at hu
  exact hu

omit [Fintype C] in
theorem copyLabel_rank_le [Fintype X] [Fintype Y] [DecidableEq A]
    (h : A → H) (M : Matrix (A × X) Y K) :
    (copyLabel h M).rank ≤ Fintype.card (Set.range h) * M.rank :=
  sendLabel_rank_le id h M

/-- Reference copy entirely local to Alice. -/
def labelReference (K A : Type*) [Field K] [DecidableEq A] : Matrix (A × A) Unit K :=
  Matrix.of fun i _ => if i.1 = i.2 then 1 else 0

omit [Fintype A] in
@[simp] theorem labelReference_rank [DecidableEq A] [Nonempty A] :
    (labelReference K A).rank = 1 := by
  have he : labelReference K A =
      (localReference K A Unit).submatrix (Equiv.refl _) (Equiv.prodUnique Unit Unit).symm := by
    ext i j
    simp [labelReference, localReference, vecMulVec_apply]
  rw [he, Matrix.rank_submatrix, rank_localReference]

omit [Fintype C] [Fintype H] in
@[simp] theorem sendLabel_reference [DecidableEq A] (f : A → C) (h : A → H) :
    sendLabel f h (labelReference K A) = oneWayProcess K f h := by
  ext ⟨c,a⟩ ⟨b,y⟩
  rw [sendLabel_apply, sum_eq_single a]
  · simp [labelReference, oneWayProcess, deterministicProcess]
  · intro i _ hi
    simp [labelReference, hi]
  · simp

omit [Fintype C] in
@[simp] theorem sendLabel_reference_rank [DecidableEq A] (f : A → C) (h : A → H) :
    (sendLabel f h (labelReference K A)).rank = Fintype.card (Set.range h) := by
  rw [sendLabel_reference, oneWayProcess_rank]

omit [Fintype C] in
@[simp] theorem copyLabel_reference_rank [DecidableEq A] (h : A → H) :
    (copyLabel h (labelReference K A)).rank = Fintype.card (Set.range h) :=
  sendLabel_reference_rank id h

/-- Exact optimal multiplier, quantified over auxiliary matrices. -/
theorem sendLabel_multiplier_iff [Nonempty A] (f : A → C) (h : A → H) (d : ℕ) :
    (∀ (X : Type u) (Y : Type) [Fintype X] [Fintype Y] (M : Matrix (A × X) Y K),
      (sendLabel f h M).rank ≤ d * M.rank) ↔ Fintype.card (Set.range h) ≤ d := by
  classical
  constructor
  · intro hall
    simpa only [sendLabel_reference_rank, labelReference_rank, Nat.mul_one]
      using hall A Unit (labelReference K A)
  · intro he X Y _ _ M
    exact (sendLabel_rank_le f h M).trans (Nat.mul_le_mul_right _ he)

omit [Fintype C] in
theorem copyLabel_multiplier_iff [Nonempty A] [DecidableEq A] (h : A → H) (d : ℕ) :
    (∀ (X : Type u) (Y : Type) [Fintype X] [Fintype Y] (M : Matrix (A × X) Y K),
      (copyLabel h M).rank ≤ d * M.rank) ↔ Fintype.card (Set.range h) ≤ d :=
  sendLabel_multiplier_iff id h d

variable {E : Type*} [PseudoMetricSpace E]

/-- The exact worst-case charge is distance times the bits of the image. -/
theorem sendLabel_greatest_gain [Nonempty A] (a b : E) (f : A → C) (h : A → H) :
    IsGreatest {p | ∃ (X : Type u) (Y : Type) (_ : Fintype X) (_ : Fintype Y)
      (M : Matrix (A × X) Y K), 0 < M.rank ∧
        p = twoSitePrice a b (sendLabel f h M) - twoSitePrice a b M}
      (dist a b * bits (Fintype.card (Set.range h))) := by
  classical
  constructor
  · refine ⟨A, Unit, inferInstance, inferInstance, labelReference K A, by simp, ?_⟩
    simp only [twoSitePrice, sendLabel_reference_rank, labelReference_rank, bits_one,
      mul_zero, sub_zero]
  · rintro _ ⟨X, Y, hX, hY, M, _, rfl⟩
    exact price_sub_le_of_rank_le a b _ _ _ (sendLabel_rank_le f h M)

omit [Fintype C] in
theorem copyLabel_greatest_gain [Nonempty A] [DecidableEq A] (a b : E) (h : A → H) :
    IsGreatest {p | ∃ (X : Type u) (Y : Type) (_ : Fintype X) (_ : Fintype Y)
      (M : Matrix (A × X) Y K), 0 < M.rank ∧
        p = twoSitePrice a b (copyLabel h M) - twoSitePrice a b M}
      (dist a b * bits (Fintype.card (Set.range h))) :=
  sendLabel_greatest_gain a b id h

end QGCT.TensorPricing
