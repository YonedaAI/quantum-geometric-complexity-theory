module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank packing with a common marginal support

A received register consists of a message with basis `M` and a private register
with basis `B`. Taking the support of the private marginal can change the rank
by at most a factor of `|M|` in either direction. Thus an orthogonal family of
nonzero received supports sharing the same marginal support has at most
`|M|²` members, independently of the private register's dimension.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace QGCT.Quantum

section FiniteSums

variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

lemma finrank_joint_le_sum (S : I → Submodule ℂ H) :
    finrank ℂ (⨆ i, S i : Submodule ℂ H) ≤ ∑ i, finrank ℂ (S i) := by
  classical
  suffices h : ∀ F : Finset I, finrank ℂ (F.sup S : Submodule ℂ H) ≤ ∑ i ∈ F, finrank ℂ (S i) by
    have e : univ.sup S = ⨆ i, S i := by rw [Finset.sup_eq_iSup]; simp
    rw [← e]
    exact h univ
  intro F
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [sup_insert, sum_insert hi]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

lemma finrank_joint_orthogonal (S : I → Submodule ℂ H)
    (ho : ∀ i j, i ≠ j → S i ⟂ S j) :
    finrank ℂ (⨆ i, S i : Submodule ℂ H) = ∑ i, finrank ℂ (S i) := by
  classical
  suffices h : ∀ F : Finset I, finrank ℂ (F.sup S : Submodule ℂ H) = ∑ i ∈ F, finrank ℂ (S i) by
    have e : univ.sup S = ⨆ i, S i := by rw [Finset.sup_eq_iSup]; simp
    rw [← e]
    exact h univ
  intro F
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    have h : S i ⟂ F.sup S := by
      rw [Finset.sup_eq_iSup, Submodule.isOrtho_iSup_right]
      intro j
      rw [Submodule.isOrtho_iSup_right]
      exact fun hj => ho i j (fun e => hi (e.symm ▸ hj))
    rw [sup_insert, sum_insert hi, ← ih, ← Submodule.finrank_sup_add_finrank_inf_eq,
      h.disjoint.eq_bot, finrank_bot, add_zero]

end FiniteSums

variable {M B : Type*} [Fintype M] [Fintype B]

/-- Extract the row at a fixed message coordinate. -/
def messageSlice (m : M) : EuclideanSpace ℂ (M × B) →ₗ[ℂ] EuclideanSpace ℂ B where
  toFun v := WithLp.toLp 2 fun b => v (m, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Span of the private-register slices of the received-state support. -/
def marginalSupport (S : Submodule ℂ (EuclideanSpace ℂ (M × B))) :
    Submodule ℂ (EuclideanSpace ℂ B) :=
  ⨆ m, S.map (messageSlice m)

theorem marginal_rank_le (S : Submodule ℂ (EuclideanSpace ℂ (M × B))) :
    finrank ℂ (marginalSupport S) ≤ Fintype.card M * finrank ℂ S := by
  calc
    _ ≤ ∑ m : M, finrank ℂ (S.map (messageSlice m)) := finrank_joint_le_sum _
    _ ≤ ∑ _ : M, finrank ℂ S := sum_le_sum fun _ _ => Submodule.finrank_map_le _ _
    _ = _ := by simp

/-- A received vector is determined by its list of slices in the marginal space. -/
theorem received_rank_le (S : Submodule ℂ (EuclideanSpace ℂ (M × B))) :
    finrank ℂ S ≤ Fintype.card M * finrank ℂ (marginalSupport S) := by
  let V := marginalSupport S
  have hm (m : M) (x : S) : messageSlice m x.val ∈ V :=
    (show S.map (messageSlice m) ≤ V from le_iSup (fun i => S.map (messageSlice i)) m)
      (Submodule.mem_map.mpr ⟨x.val, x.property, rfl⟩)
  let F : S →ₗ[ℂ] (M → V) := LinearMap.pi fun m =>
    ((messageSlice m).comp S.subtype).codRestrict V (hm m)
  have hinj : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    apply PiLp.ext
    rintro ⟨m, b⟩
    exact congrArg (fun z : V => z.val b) (congrFun h m)
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype] at h
  simpa [V] using h

omit [Fintype M] [Fintype B] in
lemma marginalSupport_iSup {I : Type*} (S : I → Submodule ℂ (EuclideanSpace ℂ (M × B))) :
    marginalSupport (⨆ i, S i) = ⨆ i, marginalSupport (S i) := by
  simp only [marginalSupport, Submodule.map_iSup]
  exact iSup_comm

/-- Rank packing at fixed private marginal support `V`. The lower bound
on each nonzero summand is retained in the first inequality. -/
theorem orthogonal_message_ranks {I : Type*} [Fintype I]
    (S : I → Submodule ℂ (EuclideanSpace ℂ (M × B)))
    (ho : ∀ i j, i ≠ j → S i ⟂ S j)
    (V : Submodule ℂ (EuclideanSpace ℂ B)) (hV : ∀ i, marginalSupport (S i) = V) :
    Fintype.card I * finrank ℂ V ≤ Fintype.card M * ∑ i, finrank ℂ (S i) ∧
      (∑ i, finrank ℂ (S i)) ≤ Fintype.card M * finrank ℂ V := by
  constructor
  · calc
      _ = ∑ _ : I, finrank ℂ V := by simp
      _ ≤ ∑ i, Fintype.card M * finrank ℂ (S i) :=
        sum_le_sum fun i _ => (hV i ▸ marginal_rank_le (S i))
      _ = _ := (mul_sum _ _ _).symm
  · rw [← finrank_joint_orthogonal S ho]
    apply (received_rank_le _).trans
    apply Nat.mul_le_mul_left
    apply Submodule.finrank_mono
    rw [marginalSupport_iSup]
    exact iSup_le fun i => (hV i).le

/-- A common nonzero private support cancels from the dimension bound. -/
theorem orthogonal_message_packing {I : Type*} [Fintype I]
    (S : I → Submodule ℂ (EuclideanSpace ℂ (M × B)))
    (ho : ∀ i j, i ≠ j → S i ⟂ S j)
    (V : Submodule ℂ (EuclideanSpace ℂ B)) (hV : ∀ i, marginalSupport (S i) = V)
    (hv : V ≠ ⊥) : Fintype.card I ≤ Fintype.card M ^ 2 := by
  obtain ⟨hl, hu⟩ := orthogonal_message_ranks S ho V hV
  have hp : 0 < finrank ℂ V := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hv)
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [sq, mul_assoc]
  exact hl.trans (Nat.mul_le_mul_left _ hu)

end QGCT.Quantum
