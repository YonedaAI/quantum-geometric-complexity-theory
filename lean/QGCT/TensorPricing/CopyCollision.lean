module

public import QGCT.TensorPricing.CopyFibers

/-!
# Loss under arbitrary deterministic two-site maps

Whenever two different pairs of input labels yield the same pair of
outputs, mark equality of two arbitrary auxiliary labels with the first
pair and inequality with the second. This gives a zero-one input with a
large identity minor and a rank-one output. Conversely, if there is no
collision, applying the transposed coefficient array recovers the input,
giving a uniform bound on the possible loss.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.TensorPricing

universe u

variable {K : Type*} [Field K] {A : Type u} {B C D X Y : Type*}

/-- The marked input depends on whether the auxiliary labels agree. -/
def collisionWitness (K X : Type*) [Field K] [DecidableEq X] [DecidableEq A]
    [DecidableEq B] (i j : A × B) : Matrix (A × X) (B × X) K :=
  Matrix.of fun a b => if (a.1, b.1) = (if a.2 = b.2 then i else j) then 1 else 0

theorem collisionWitness_boolean [DecidableEq X] [DecidableEq A] [DecidableEq B]
    (i j : A × B) (x : A × X) (y : B × X) :
    collisionWitness K X i j x y = 0 ∨ collisionWitness K X i j x y = 1 := by
  simp only [collisionWitness, Matrix.of_apply]
  split_ifs <;> simp

theorem rank_collisionWitness_ge [Fintype B] [Fintype X] [DecidableEq X]
    [DecidableEq A] [DecidableEq B] {i j : A × B} (hne : i ≠ j) :
    Fintype.card X ≤ (collisionWitness K X i j).rank := by
  let l := fun x : X => (i.1,x)
  let r := fun x : X => (i.2,x)
  have he : (collisionWitness K X i j).submatrix l r = 1 := by
    ext x y
    by_cases hxy : x = y <;> simp [l, r, collisionWitness, hxy, hne, Matrix.one_apply]
  have hr := (collisionWitness K X i j).rank_submatrix_le_of_finite_width l r
  rwa [he, Matrix.rank_one] at hr

variable [Fintype A] [Fintype B] [DecidableEq C] [DecidableEq D]

/-- Group together the two output coordinates of a deterministic process. -/
def jointOutput (f : A → B → C) (g : A → B → D) (i : A × B) : C × D :=
  (f i.1 i.2, g i.1 i.2)

theorem applyProcess_collisionWitness [DecidableEq X] [DecidableEq A] [DecidableEq B]
    (f : A → B → C) (g : A → B → D) {i j : A × B}
    (he : jointOutput f g i = jointOutput f g j) :
    applyProcess (deterministicProcess K f g) (collisionWitness K X i j) =
      vecMulVec (fun c => if c.1 = f i.1 i.2 then 1 else 0)
        (fun d => if d.1 = g i.1 i.2 then 1 else 0) := by
  ext ⟨c,x⟩ ⟨d,y⟩
  simp only [applyProcess, collisionWitness, Matrix.of_apply]
  rw [sum_eq_single (if x = y then i else j)]
  · have hf := congrArg Prod.fst he
    have hg := congrArg Prod.snd he
    simp only [jointOutput] at hf hg
    by_cases hxy : x = y <;>
      simp [hxy, deterministicProcess, vecMulVec_apply, hf, hg, and_comm, ← ite_and]
  · intro z _ hz
    simp [hz]
  · simp

variable [Fintype D]

@[simp] theorem rank_applyProcess_collisionWitness [Fintype X] [Nonempty X] [DecidableEq X]
    [DecidableEq A] [DecidableEq B] (f : A → B → C) (g : A → B → D) {i j : A × B}
    (he : jointOutput f g i = jointOutput f g j) :
    (applyProcess (deterministicProcess K f g) (collisionWitness K X i j)).rank = 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine le_antisymm ?_ ?_
  · rw [applyProcess_collisionWitness f g he]
    exact Matrix.rank_vecMulVec_le _ _
  · let l := fun _ : Unit => (f i.1 i.2,x)
    let r := fun _ : Unit => (g i.1 i.2,x)
    have hm : (applyProcess (deterministicProcess K f g)
        (collisionWitness K X i j)).submatrix l r = 1 := by
      ext u v
      simp [l, r, applyProcess_collisionWitness f g he, vecMulVec_apply]
    have hr := (applyProcess (deterministicProcess K f g)
      (collisionWitness K X i j)).rank_submatrix_le_of_finite_width l r
    rwa [hm, Matrix.rank_one, Fintype.card_unit] at hr

variable {E : Type*} [PseudoMetricSpace E]

/-- A collision can hide arbitrarily much price in matrices with only
zero-one coefficients. There is no cancellation in this construction. -/
theorem deterministic_loss_unbounded (K : Type*) [Field K] (a b : E) (hab : 0 < dist a b)
    (f : A → B → C) (g : A → B → D) (hn : ¬ Function.Injective (jointOutput f g)) (L : ℝ) :
    ∃ (n : ℕ) (M : Matrix (A × Fin n) (B × Fin n) K),
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧ 0 < M.rank ∧
      (applyProcess (deterministicProcess K f g) M).rank = 1 ∧
      L < twoSitePrice a b M - twoSitePrice a b (applyProcess (deterministicProcess K f g) M) := by
  classical
  obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hn
  obtain ⟨m, hm⟩ := exists_nat_gt (L / dist a b)
  have hp : 0 < (2 : ℕ) ^ m := by positivity
  have : Nonempty (Fin (2 ^ m)) := Fin.pos_iff_nonempty.mp hp
  have hr : 2 ^ m ≤ (collisionWitness K (Fin (2 ^ m)) i j).rank := by
    simpa only [Fintype.card_fin] using
      rank_collisionWitness_ge (K := K) (X := Fin (2 ^ m)) hne
  refine ⟨2 ^ m, collisionWitness K _ i j, collisionWitness_boolean _ _, hp.trans_le hr,
    rank_applyProcess_collisionWitness f g he, ?_⟩
  rw [twoSitePrice, twoSitePrice, rank_applyProcess_collisionWitness f g he, bits_one,
    mul_zero, sub_zero]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (bits_mono hp hr) dist_nonneg)
  simpa [mul_comm] using (div_lt_iff₀ hab).mp hm

variable [Fintype C]

/-- Swap local output with local input on each leg. -/
def reverseProcess (T : Matrix (C × A) (D × B) K) : Matrix (A × C) (B × D) K :=
  T.submatrix (Equiv.prodComm A C) (Equiv.prodComm B D)

omit [Fintype A] [Fintype B] [DecidableEq C] [DecidableEq D] [Fintype D] [Fintype C] in
@[simp] theorem rank_reverseProcess (T : Matrix (C × A) (D × B) K) :
    (reverseProcess T).rank = T.rank :=
  Matrix.rank_submatrix _ _ _

theorem applyProcess_deterministic_recover (f : A → B → C) (g : A → B → D)
    (hf : Function.Injective (jointOutput f g)) (M : Matrix (A × X) (B × Y) K) :
    applyProcess (reverseProcess (deterministicProcess K f g))
      (applyProcess (deterministicProcess K f g) M) = M := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [applyProcess, Matrix.of_apply, sum_eq_single (f i j,g i j)]
  · have he : reverseProcess (deterministicProcess K f g) (i,f i j) (j,g i j) = 1 := by
      simp [reverseProcess, deterministicProcess]
    rw [he, one_mul, applyProcess, Matrix.of_apply, sum_eq_single (i,j)]
    · simp [deterministicProcess]
    · intro z _ hz
      have hn : ¬ (f i j = f z.1 z.2 ∧ g i j = g z.1 z.2) :=
        fun h => hz (hf (show jointOutput f g (i,j) = jointOutput f g z
          from Prod.ext h.1 h.2)).symm
      simp [deterministicProcess, hn]
    · simp
  · intro z _ hz
    have hn : ¬ (z.1 = f i j ∧ z.2 = g i j) := fun h => hz (Prod.ext h.1 h.2)
    simp [reverseProcess, deterministicProcess, hn]
  · simp

/-- All collision-free deterministic maps have the forward process
rank as a uniform reverse bound. It need not be the optimal bound. -/
theorem deterministic_reverse_rank_le [Fintype X] [Fintype Y]
    (f : A → B → C) (g : A → B → D) (hf : Function.Injective (jointOutput f g))
    (M : Matrix (A × X) (B × Y) K) :
    M.rank ≤ (deterministicProcess K f g).rank *
      (applyProcess (deterministicProcess K f g) M).rank := by
  have he := rank_applyProcess_le (reverseProcess (deterministicProcess K f g))
    (applyProcess (deterministicProcess K f g) M)
  rwa [applyProcess_deterministic_recover f g hf, rank_reverseProcess] at he

/-- Losses with both input and output nonzero. The auxiliary labels may
be arbitrary finite types in the lowest universe. -/
def contextLosses (a b : E) (T : Matrix (C × A) (D × B) K) : Set ℝ :=
  {p | ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (M : Matrix (A × X) (B × Y) K),
    0 < M.rank ∧ 0 < (applyProcess T M).rank ∧
      p = twoSitePrice a b M - twoSitePrice a b (applyProcess T M)}

/-- A uniform loss bound at positive distance characterizes joint injectivity. -/
theorem deterministic_bounded_loss_iff (a b : E) (hab : 0 < dist a b)
    (f : A → B → C) (g : A → B → D) :
    BddAbove (contextLosses a b (deterministicProcess K f g)) ↔
      Function.Injective (jointOutput f g) := by
  constructor
  · rintro ⟨L, hL⟩
    by_contra hn
    obtain ⟨n, M, _, hp, he, hl⟩ := deterministic_loss_unbounded K a b hab f g hn L
    exact hl.not_ge (hL ⟨Fin n, Fin n, inferInstance, inferInstance, M, hp, he.symm ▸
      Nat.one_pos, rfl⟩)
  · intro hf
    refine ⟨twoSitePrice a b (deterministicProcess K f g), ?_⟩
    rintro _ ⟨X, Y, hX, hY, M, _, _, rfl⟩
    exact price_sub_le_of_rank_le a b _ _ _ (deterministic_reverse_rank_le f g hf M)

/-- A uniform reverse multiplier tests all finite auxiliary contexts. -/
def ReverseRankMultiplier (T : Matrix (C × A) (D × B) K) (d : ℕ) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (M : Matrix (A × X) (B × Y) K),
    M.rank ≤ d * (applyProcess T M).rank

omit [Fintype C] in
theorem ReverseRankMultiplier.injective {f : A → B → C} {g : A → B → D} {d : ℕ}
    (hm : ReverseRankMultiplier (deterministicProcess K f g) d) :
    Function.Injective (jointOutput f g) := by
  classical
  by_contra hn
  obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hn
  have hr := hm (Fin (d + 1)) (Fin (d + 1)) (collisionWitness K _ i j)
  have hl := (rank_collisionWitness_ge hne).trans hr
  rw [Fintype.card_fin, rank_applyProcess_collisionWitness f g he, Nat.mul_one] at hl
  exact (Nat.not_succ_le_self d) hl

theorem deterministic_reverse_bounded_iff (f : A → B → C) (g : A → B → D) :
    (∃ d, ReverseRankMultiplier (deterministicProcess K f g) d) ↔
      Function.Injective (jointOutput f g) := by
  constructor
  · rintro ⟨_, hm⟩
    exact hm.injective
  · intro hf
    exact ⟨_, fun _ _ _ _ M => deterministic_reverse_rank_le f g hf M⟩

end QGCT.TensorPricing
