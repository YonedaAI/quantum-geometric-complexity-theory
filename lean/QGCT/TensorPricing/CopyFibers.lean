module

public import QGCT.TensorPricing.CopyErasure

/-!
# Reverse cost of sending a label

If the retained and transmitted values together distinguish input labels,
the optimal reverse rank multiplier is the size of the largest fiber of the
retained value. To see this, project a basis of output rows onto individual
transmitted labels. Each basis row contributes at most as many nonzero
projections as there are labels in its own fiber. This also gives a bound
sensitive to which fibers the basis uses.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset Submodule

namespace QGCT.TensorPricing

universe u

variable {K : Type*} [Field K] {A : Type u} {C H X Y : Type*}
    [Fintype A] [DecidableEq C] [DecidableEq H]

/-- When the pair of output labels is faithful, a marked output entry
recovers its input coefficient. -/
theorem sendLabel_recover (f : A → C) (h : A → H)
    (hf : Function.Injective (fun i => (f i, h i))) (M : Matrix (A × X) Y K)
    (i : A) (x : X) (y : Y) :
    sendLabel f h M (f i,x) (h i,y) = M (i,x) y := by
  rw [sendLabel_apply, sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right fun H => hj (hf (Prod.ext H.1 H.2)).symm
  · simp

/-- Read the block of a row corresponding to one value at Bob. -/
private def readLabel (b : H) : (H × Y → K) →ₗ[K] (Y → K) where
  toFun v y := v (b,y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype X] [Fintype Y]

/-- A row spanning set of the output controls the rank of the input.
Count each output row with the multiplicity of its own retained label. -/
theorem rank_le_sum_fibers_of_span (f : A → C) (h : A → H)
    (hf : Function.Injective (fun i => (f i, h i))) (M : Matrix (A × X) Y K)
    {S : Type*} [Fintype S] (a : S → C × X)
    (hs : span K (Set.range ((sendLabel f h M).row ∘ a)) =
      span K (Set.range (sendLabel f h M).row)) :
    M.rank ≤ ∑ r, Fintype.card {i // f i = (a r).1} := by
  let N := sendLabel f h M
  let J := Σ r : S, {i // f i = (a r).1}
  let V : J → Y → K := fun z => M.row (z.2.val, (a z.1).2)
  have hproj (b : H) :
      span K (Set.range N.row) ≤ (span K (Set.range V)).comap (readLabel b) := by
    rw [show span K (Set.range N.row) = _ from hs.symm]
    refine span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    apply mem_comap.mpr
    by_cases hb : ∃ i, f i = (a r).1 ∧ h i = b
    · obtain ⟨i, hi, rfl⟩ := hb
      apply subset_span
      refine ⟨⟨r, i, hi⟩, ?_⟩
      funext y
      change M (i, (a r).2) y = sendLabel f h M ((a r).1, (a r).2) (h i,y)
      rw [← hi, sendLabel_recover f h hf]
    · have hz : readLabel b ((N.row ∘ a) r) = 0 := by
        funext y
        change sendLabel f h M ((a r).1, (a r).2) (b,y) = 0
        rw [sendLabel_apply]
        refine sum_eq_zero fun i _ => ite_eq_right fun H => ?_
        exact hb ⟨i, H.1.symm, H.2.symm⟩
      rw [hz]
      exact zero_mem _
  have hspan : span K (Set.range M.row) ≤ span K (Set.range V) := by
    refine span_le.mpr ?_
    rintro _ ⟨⟨i,x⟩, rfl⟩
    have hr : N.row (f i,x) ∈ span K (Set.range N.row) := subset_span ⟨_, rfl⟩
    have he : M.row (i,x) = readLabel (h i) (N.row (f i,x)) :=
      funext fun y => (sendLabel_recover f h hf M i x y).symm
    rw [he]
    exact mem_comap.mp (hproj (h i) hr)
  rw [← Matrix.finrank_span_range_row]
  exact (Submodule.finrank_mono hspan).trans
    ((finrank_range_le_card (R := K) V).trans_eq (Fintype.card_sigma))

variable [Fintype C]

/-- Largest number of input labels sharing a retained value. -/
def largestFiber (f : A → C) : ℕ :=
  univ.sup fun c => Fintype.card {i // f i = c}

theorem fiber_le_largestFiber (f : A → C) (c : C) :
    Fintype.card {i // f i = c} ≤ largestFiber f :=
  le_sup (f := fun c => Fintype.card {i // f i = c}) (mem_univ c)

variable [Fintype H]

/-- Sharp reverse rank bound. -/
theorem sendLabel_reverse_rank_le (f : A → C) (h : A → H)
    (hf : Function.Injective (fun i => (f i, h i))) (M : Matrix (A × X) Y K) :
    M.rank ≤ largestFiber f * (sendLabel f h M).rank := by
  classical
  obtain ⟨S, a, ha, hs, hi⟩ := exists_linearIndependent' K (sendLabel f h M).row
  let _ := Fintype.ofInjective a ha
  have hcard : Fintype.card S = (sendLabel f h M).rank := by
    rw [← finrank_span_eq_card hi, hs, Matrix.finrank_span_range_row]
  refine (rank_le_sum_fibers_of_span f h hf M a hs).trans ?_
  calc
    _ ≤ ∑ _ : S, largestFiber f := sum_le_sum fun r _ => fiber_le_largestFiber f (a r).1
    _ = _ := by simp [hcard, Nat.mul_comm]

/-- Entangle only the labels in one retained fiber with a local index at Bob. -/
def fiberWitness (K : Type*) [Field K] [DecidableEq A] (f : A → C) (c : C) :
    Matrix (A × PUnit.{u+1}) {i // f i = c} K :=
  Matrix.of fun i j => if i.1 = j.val then 1 else 0

omit [Fintype C] in
@[simp] theorem rank_fiberWitness [DecidableEq A] (f : A → C) (c : C) :
    (fiberWitness K f c).rank = Fintype.card {i // f i = c} := by
  refine le_antisymm (Matrix.rank_le_card_width _) ?_
  let a := fun j : {i // f i = c} => (j.val, (PUnit.unit : PUnit.{u+1}))
  have he : (fiberWitness K f c).submatrix a id = 1 := by
    ext i j
    simp [fiberWitness, Matrix.one_apply, a, Subtype.val_inj]
  have hr := (fiberWitness K f c).rank_submatrix_le_of_finite_width a id
  rwa [he, Matrix.rank_one] at hr

omit [Fintype C] [Fintype H] in
theorem sendLabel_fiberWitness [DecidableEq A] (f : A → C) (h : A → H) (c : C) :
    sendLabel f h (fiberWitness K f c) =
      vecMulVec (fun i => if i.1 = c then 1 else 0)
        (fun j => if j.1 = h j.2.val then 1 else 0) := by
  ext ⟨d,x⟩ ⟨b,j⟩
  rw [sendLabel_apply, sum_eq_single j.val]
  · simp [fiberWitness, j.property, vecMulVec_apply, and_comm, ← ite_and]
  · intro i _ hi
    simp [fiberWitness, hi]
  · simp

omit [Fintype C] in
@[simp] theorem rank_sendLabel_fiberWitness [DecidableEq A] (f : A → C) (h : A → H)
    (c : C) [Nonempty {i // f i = c}] :
    (sendLabel f h (fiberWitness K f c)).rank = 1 := by
  obtain ⟨j⟩ := ‹Nonempty {i // f i = c}›
  refine le_antisymm ?_ ?_
  · rw [sendLabel_fiberWitness]
    exact Matrix.rank_vecMulVec_le _ _
  · let l := fun _ : Unit => (c, (PUnit.unit : PUnit.{u+1}))
    let r := fun _ : Unit => (h j.val,j)
    have he : (sendLabel f h (fiberWitness K f c)).submatrix l r = 1 := by
      ext i k
      simp [l, r, sendLabel_fiberWitness, vecMulVec_apply]
    have hr := (sendLabel f h (fiberWitness K f c)).rank_submatrix_le_of_finite_width l r
    rwa [he, Matrix.rank_one, Fintype.card_unit] at hr

theorem exists_largestFiber [Nonempty A] (f : A → C) :
    ∃ c, Nonempty {i // f i = c} ∧ largestFiber f = Fintype.card {i // f i = c} := by
  obtain ⟨i⟩ := ‹Nonempty A›
  obtain ⟨c, _, hc⟩ := exists_mem_eq_sup univ ⟨f i, mem_univ _⟩
    (fun c => Fintype.card {j // f j = c})
  refine ⟨c, Fintype.card_pos_iff.mp ?_, hc⟩
  rw [← hc]
  exact (Fintype.card_pos_iff.mpr ⟨⟨i, rfl⟩⟩).trans_le (fiber_le_largestFiber f (f i))

/-- Exact worst possible loss, over all auxiliary dimensions. The output
also has positive rank in the extremal construction. -/
theorem sendLabel_greatest_loss [Nonempty A] {E : Type*} [PseudoMetricSpace E]
    (a b : E) (f : A → C) (h : A → H) (hf : Function.Injective (fun i => (f i, h i))) :
    IsGreatest {p | ∃ (X Y : Type u) (_ : Fintype X) (_ : Fintype Y)
      (M : Matrix (A × X) Y K), 0 < M.rank ∧ 0 < (sendLabel f h M).rank ∧
        p = twoSitePrice a b M - twoSitePrice a b (sendLabel f h M)}
      (dist a b * bits (largestFiber f)) := by
  classical
  constructor
  · obtain ⟨c, hn, hc⟩ := exists_largestFiber f
    refine ⟨PUnit, {i // f i = c}, inferInstance, inferInstance,
      fiberWitness K f c, ?_, ?_, ?_⟩
    · rw [rank_fiberWitness]
      exact Fintype.card_pos
    · simp
    · simp [hc, twoSitePrice]
  · rintro _ ⟨X, Y, hX, hY, M, _, _, rfl⟩
    exact price_sub_le_of_rank_le a b _ _ _ (sendLabel_reverse_rank_le f h hf M)

end QGCT.TensorPricing
