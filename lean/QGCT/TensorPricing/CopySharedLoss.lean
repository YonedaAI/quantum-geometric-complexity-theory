module

public import QGCT.TensorPricing.CopyBoolean

/-!
# Recovery and loss with initially shared data

Erase the right copy of the common label to stack the input blocks
vertically. On this representation a shared process is an ordinary
deterministic map. If its full output pair is injective then every input
block is recovered separately from the same output. If two input triples
collide, a zero-one matrix with a large identity minor survives stacking
while its output has rank one.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.TensorPricing

variable {K S A B C D X Y E : Type*} [Field K]

/-- Vertical concatenation keeps the common label only on the left. -/
def stackInput (M : S → Matrix (A × X) (B × Y) K) :
    Matrix ((S × A) × X) (B × Y) K :=
  Matrix.of fun i j => M i.1.1 (i.1.2,i.2) j

/-- Regard the shared label as part of the left input. -/
def withShared (f : S → A → B → C) : S × A → B → C :=
  fun i => f i.1 i.2

variable [Fintype S] [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [DecidableEq S]

/-- Forgetting a copy is a local erasure. -/
theorem stackInput_rank_le (M : S → Matrix (A × X) (B × Y) K) :
    (stackInput M).rank ≤ (blockDiagonal M).rank := by
  let e := (Equiv.prodAssoc S A X).trans (Equiv.prodComm S (A × X))
  let N := (blockDiagonal M).submatrix e (Equiv.prodComm S (B × Y))
  have he : (eraseLabel Nᵀ)ᵀ = stackInput M := by
    ext ⟨⟨s,i⟩,x⟩ j
    simp [eraseLabel, stackInput, N, e, Matrix.blockDiagonal_apply]
  have hr := eraseLabel_rank_le Nᵀ
  rw [← Matrix.rank_transpose (eraseLabel _), he, Matrix.rank_transpose] at hr
  exact hr.trans_eq (Matrix.rank_submatrix _ _ _)

variable [DecidableEq C] [DecidableEq D]

omit [Fintype X] [Fintype Y] [DecidableEq S] in
theorem sharedOutput_stack (f : S → A → B → C) (g : S → A → B → D)
    (M : S → Matrix (A × X) (B × Y) K) :
    sharedOutput (fun s => deterministicProcess K (f s) (g s)) M =
      applyProcess (deterministicProcess K (withShared f) (withShared g)) (stackInput M) := by
  ext i j
  simp only [sharedOutput, Matrix.sum_apply, applyProcess, deterministicProcess, withShared,
    stackInput, Fintype.sum_prod_type, Matrix.of_apply]
  rfl

variable [Fintype C] [Fintype D]

omit [Fintype X] [Fintype Y] [DecidableEq S] in
/-- Every component can be read from the complete output using only the
reverse array of its own branch. -/
theorem sharedOutput_recover (f : S → A → B → C) (g : S → A → B → D)
    (hi : Function.Injective (jointOutput (withShared f) (withShared g)))
    (M : S → Matrix (A × X) (B × Y) K) (s : S) :
    applyProcess (reverseProcess (deterministicProcess K (f s) (g s)))
      (sharedOutput (fun t => deterministicProcess K (f t) (g t)) M) = M s := by
  rw [sharedOutput_stack]
  have he := applyProcess_deterministic_recover _ _ hi (stackInput M)
  ext ⟨i,x⟩ j
  exact congrArg (fun N => N ((s,i), x) j) he

/-- Sum the reverse bounds for all recovered blocks. -/
theorem shared_reverse_rank_le (f : S → A → B → C) (g : S → A → B → D)
    (hi : Function.Injective (jointOutput (withShared f) (withShared g)))
    (M : S → Matrix (A × X) (B × Y) K) :
    (blockDiagonal M).rank ≤ (∑ s, (deterministicProcess K (f s) (g s)).rank) *
      (sharedOutput (fun s => deterministicProcess K (f s) (g s)) M).rank := by
  rw [Triangle.rank_blockDiagonal, sum_mul]
  refine sum_le_sum fun s _ => ?_
  have he := rank_applyProcess_le (reverseProcess (deterministicProcess K (f s) (g s)))
    (sharedOutput (fun t => deterministicProcess K (f t) (g t)) M)
  rwa [sharedOutput_recover f g hi, rank_reverseProcess] at he

variable [PseudoMetricSpace E]

def sharedLosses (a b : E) (T : S → Matrix (C × A) (D × B) K) : Set ℝ :=
  {p | ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
      (M : S → Matrix (A × X) (B × Y) K), 0 < (blockDiagonal M).rank ∧
        0 < (sharedOutput T M).rank ∧
        p = twoSitePrice a b (blockDiagonal M) - twoSitePrice a b (sharedOutput T M)}

omit [Fintype C] in
theorem shared_loss_unbounded (K : Type*) [Field K] (a b : E) (hab : 0 < dist a b)
    (f : S → A → B → C) (g : S → A → B → D)
    (hn : ¬ Function.Injective (jointOutput (withShared f) (withShared g))) (L : ℝ) :
    ∃ (n : ℕ) (M : S → Matrix (A × Fin n) (B × Fin n) K),
      (∀ s i j, M s i j = 0 ∨ M s i j = 1) ∧ 0 < (blockDiagonal M).rank ∧
      (sharedOutput (fun s => deterministicProcess K (f s) (g s)) M).rank = 1 ∧
      L < twoSitePrice a b (blockDiagonal M) -
        twoSitePrice a b (sharedOutput (fun s => deterministicProcess K (f s) (g s)) M) := by
  obtain ⟨n, N, hN, hp, he, hl⟩ := deterministic_loss_unbounded K a b hab _ _ hn L
  let M := fun s : S => N.submatrix (fun i : A × Fin n => ((s,i.1),i.2)) id
  have hr : N.rank ≤ (blockDiagonal M).rank := stackInput_rank_le M
  refine ⟨n, M, fun s i j => hN ((s,i.1),i.2) j, hp.trans_le hr, ?_, ?_⟩
  · rw [sharedOutput_stack]
    exact he
  · rw [sharedOutput_stack]
    exact hl.trans_le (sub_le_sub
      (mul_le_mul_of_nonneg_left (bits_mono hp hr) dist_nonneg) le_rfl)

/-- The bounded-loss criterion includes collisions between different
values of a label initially known at both sites. -/
theorem shared_bounded_loss_iff (a b : E) (hab : 0 < dist a b)
    (f : S → A → B → C) (g : S → A → B → D) :
    BddAbove (sharedLosses a b (fun s => deterministicProcess K (f s) (g s))) ↔
      Function.Injective (jointOutput (withShared f) (withShared g)) := by
  constructor
  · rintro ⟨L, hL⟩
    by_contra hn
    obtain ⟨n, M, _, hp, he, hl⟩ := shared_loss_unbounded K a b hab f g hn L
    exact hl.not_ge (hL ⟨Fin n, Fin n, inferInstance, inferInstance, M, hp, he.symm ▸
      Nat.one_pos, rfl⟩)
  · intro hi
    refine ⟨dist a b * bits (∑ s, (deterministicProcess K (f s) (g s)).rank), ?_⟩
    rintro _ ⟨X, Y, hX, hY, M, _, _, rfl⟩
    exact price_sub_le_of_rank_le a b _ _ _ (shared_reverse_rank_le f g hi M)

end QGCT.TensorPricing
