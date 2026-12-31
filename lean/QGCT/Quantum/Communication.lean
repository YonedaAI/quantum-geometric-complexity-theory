module

public import QGCT.Quantum.CommunicationRank
public import QGCT.Quantum.Measurement

/-!
# Exact one-way quantum communication with shared entanglement

Alice's local input determines a family of subnormalized vectors on the
message and Bob registers. An index `a` is a basis label of Alice's retained
private register. Bob sees the sum of their pure-state density matrices,
so his probability is the sum of the branch probabilities. He chooses a
joint binary POVM using only his own local input.

The constraint on a valid encoding is that discarding the message leaves
Bob's original marginal independent of Alice's input. Equality is imposed
on all rank-one tests of that marginal.
-/

@[expose] public section

noncomputable section

open Finset Module
open Cslib.Quantum (POVM)

namespace QGCT.Quantum

variable {A M B : Type*}

section Branches

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Support of a mixed state represented by a list of unnormalized pure branches. -/
def receivedSupport (v : A → H) := Submodule.span ℂ (Set.range v)

private lemma mem_orthogonal_iff_ker (S : Submodule ℂ H) (u : H) :
    u ∈ Sᗮ ↔ S ≤ LinearMap.ker (innerₛₗ ℂ u) := by
  rw [Submodule.mem_orthogonal']
  exact ⟨fun h x hx => h x hx, fun h x hx => h hx⟩

lemma receivedSupport_orthogonal {v w : A → H} (h : ∀ i j, inner ℂ (v i) (w j) = 0) :
    receivedSupport v ⟂ receivedSupport w := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply (mem_orthogonal_iff_ker _ _).mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact h i j

variable [Fintype A]

lemma receivedSupport_pos (v : A → H) [FiniteDimensional ℂ H]
    (hv : ∑ a, ‖v a‖ ^ 2 = 1) : 0 < finrank ℂ (receivedSupport v) := by
  apply Nat.pos_of_ne_zero
  intro h
  have he := Submodule.finrank_eq_zero.mp h
  have hz (a : A) : v a = 0 := by
    have hm : v a ∈ receivedSupport v := Submodule.subset_span (Set.mem_range_self _)
    rwa [he, Submodule.mem_bot] at hm
  simp [hz] at hv

/-- Perfect separation of mixed states forces orthogonality of their entire
supports, with no rank or purity assumption on either received state. -/
theorem exact_effect_orthogonal (v w : A → H) (hv : ∑ a, ‖v a‖ ^ 2 = 1)
    (E : Module.End ℂ H) (hE : IsEffect E)
    (h₁ : ∑ a, prob E (v a) = 1) (h₀ : ∑ a, prob E (w a) = 0) :
    receivedSupport v ⟂ receivedSupport w := by
  have hcm : ∑ a, (‖v a‖ ^ 2 - prob E (v a)) = 0 := by
    rw [sum_sub_distrib, hv, h₁, sub_self]
  have h₁' := (sum_eq_zero_iff_of_nonneg
    (fun a _ => sub_nonneg.mpr (hE (v a)).2)).mp hcm
  have h₀' := (sum_eq_zero_iff_of_nonneg (fun a _ => (hE (w a)).1)).mp h₀
  apply receivedSupport_orthogonal
  intro i j
  have h := homogeneous_overlap_bound E hE (v i) (w j)
  rw [weightedError, h₁' i (mem_univ _), h₀' j (mem_univ _), add_zero, zero_mul] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

end Branches

variable [Fintype A] [Fintype M] [Fintype B]

/-- Quadratic form of Bob's marginal after tracing out the message and Alice.
For a unit vector `b` this is the probability of the rank-one test at `b`. -/
def marginalWeight (v : A → EuclideanSpace ℂ (M × B)) (b : EuclideanSpace ℂ B) : ℝ :=
  ∑ m, ∑ a, ‖inner ℂ b (messageSlice m (v a))‖ ^ 2

lemma marginalWeight_zero_iff (v : A → EuclideanSpace ℂ (M × B)) (b : EuclideanSpace ℂ B) :
    marginalWeight v b = 0 ↔ b ∈ (marginalSupport (receivedSupport v))ᗮ := by
  rw [marginalWeight, mem_orthogonal_iff_ker, marginalSupport, iSup_le_iff,
    sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [mem_univ, forall_true_left, sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
    sq_eq_zero_iff, norm_eq_zero, Submodule.map_le_iff_le_comap, receivedSupport,
    Submodule.span_le, Set.range_subset_iff, SetLike.mem_coe, Submodule.mem_comap,
    LinearMap.mem_ker, innerₛₗ_apply_apply]

theorem marginalSupport_eq_of_weights (v w : A → EuclideanSpace ℂ (M × B))
    (h : ∀ b, marginalWeight v b = marginalWeight w b) :
    marginalSupport (receivedSupport v) = marginalSupport (receivedSupport w) := by
  have he : (marginalSupport (receivedSupport v))ᗮ =
      (marginalSupport (receivedSupport w))ᗮ := by
    ext b
    rw [← marginalWeight_zero_iff, ← marginalWeight_zero_iff, h]
  rw [← (marginalSupport (receivedSupport v)).orthogonal_orthogonal, he,
    Submodule.orthogonal_orthogonal]

/-- An exact-message model with arbitrary finite private registers. The message
has dimension `|M|`, Alice keeps `A` and Bob initially holds `B`. -/
structure OneWay (X Y A M B : Type*) [Fintype A] [Fintype M] [Fintype B]
    [DecidableEq M] [DecidableEq B] where
  send : X → A → EuclideanSpace ℂ (M × B)
  normalized : ∀ x, ∑ a, ‖send x a‖ ^ 2 = 1
  privateFixed : ∀ x x' b, marginalWeight (send x) b = marginalWeight (send x') b
  measure : Y → POVM Bool (M × B)

namespace OneWay

variable {X Y : Type*} [DecidableEq M] [DecidableEq B]

/-- Bob can use any joint binary POVM on his full private register and the message. -/
def accept (P : OneWay X Y A M B) (x : X) (y : Y) : ℝ :=
  ∑ a, (P.measure y).prob (P.send x a) true

theorem supports_orthogonal (P : OneWay X Y A M B) (x x' : X) (y : Y)
    (h₁ : P.accept x y = 1) (h₀ : P.accept x' y = 0) :
    receivedSupport (P.send x) ⟂ receivedSupport (P.send x') := by
  let p (b : Bool) : ℝ := if b then 1 else 0
  have hp : ∀ b, p b ∈ Set.Icc (0 : ℝ) 1 := by intro b; cases b <;> simp [p]
  apply exact_effect_orthogonal _ _ (P.normalized x) _ (postprocess_isEffect (P.measure y) p hp)
  · simpa [prob_postprocess, Fintype.sum_bool, p, accept] using h₁
  · simpa [prob_postprocess, Fintype.sum_bool, p, accept] using h₀

/-- Exact computation of a two-party Boolean relation. -/
def Exact (P : OneWay X Y A M B) (f : X → Y → Bool) : Prop :=
  ∀ x y, P.accept x y = if f x y then 1 else 0

/-- Number of mutually orthogonal received supports. The first bound is
independent of entanglement, the second is sharper for small private registers. -/
theorem packing {I : Type*} [Fintype I] (P : OneWay X Y A M B) (x : I → X)
    (ho : ∀ i j, i ≠ j → receivedSupport (P.send (x i)) ⟂ receivedSupport (P.send (x j))) :
    Fintype.card I ≤ min (Fintype.card M ^ 2) (Fintype.card M * Fintype.card B) := by
  let S (i : I) := receivedSupport (P.send (x i))
  have hS (i : I) : 1 ≤ finrank ℂ (S i) := receivedSupport_pos _ (P.normalized (x i))
  apply le_min
  · cases isEmpty_or_nonempty I with
    | inl he => simp
    | inr hn =>
      obtain ⟨i₀⟩ := hn
      let V := marginalSupport (S i₀)
      have hV (i : I) : marginalSupport (S i) = V :=
        marginalSupport_eq_of_weights _ _ (P.privateFixed _ _)
      apply orthogonal_message_packing S ho V hV
      intro hz
      have h := (hS i₀).trans (received_rank_le (S i₀))
      rw [hV, hz, finrank_bot, mul_zero] at h
      exact Nat.not_succ_le_zero _ h
  · calc
      _ = ∑ _ : I, 1 := by simp
      _ ≤ ∑ i, finrank ℂ (S i) := sum_le_sum fun i _ => hS i
      _ = finrank ℂ (⨆ i, S i : Submodule ℂ (EuclideanSpace ℂ (M × B))) :=
        (finrank_joint_orthogonal S ho).symm
      _ ≤ finrank ℂ (EuclideanSpace ℂ (M × B)) := Submodule.finrank_le _
      _ = _ := by rw [finrank_euclideanSpace, Fintype.card_prod]

/-- Exact one-way communication must distinguish *every distinct row* of
the communication table, even if the distinguishing column depends on the pair. -/
theorem Exact.row_packing {I : Type*} [Fintype I] {P : OneWay X Y A M B}
    {f : X → Y → Bool} (hP : P.Exact f) (x : I → X)
    (hinj : Function.Injective (fun i => f (x i))) :
    Fintype.card I ≤ min (Fintype.card M ^ 2) (Fintype.card M * Fintype.card B) := by
  apply P.packing x
  intro i j hij
  have hne : f (x i) ≠ f (x j) := mt (@hinj i j) hij
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hne
  cases hi : f (x i) y <;> cases hj : f (x j) y <;> simp [hi, hj] at hy
  · exact (P.supports_orthogonal (x j) (x i) y (by simp [hP _ _, hj])
      (by simp [hP _ _, hi])).symm
  · exact P.supports_orthogonal (x i) (x j) y (by simp [hP _ _, hi])
      (by simp [hP _ _, hj])

/-- The two off-diagonal entries of a fooling pair need not both be false. -/
theorem Exact.fooling_packing {I : Type*} [Fintype I] {P : OneWay X Y A M B}
    {f : X → Y → Bool} (hP : P.Exact f) (x : I → X) (y : I → Y)
    (hdiag : ∀ i, f (x i) (y i) = true)
    (hcross : ∀ i j, f (x i) (y j) = true → f (x j) (y i) = true → i = j) :
    Fintype.card I ≤ min (Fintype.card M ^ 2) (Fintype.card M * Fintype.card B) := by
  apply hP.row_packing x
  intro i j h
  exact hcross i j ((congrFun h (y j)).trans (hdiag j)) ((congrFun h (y i)).symm.trans (hdiag i))

end OneWay

end QGCT.Quantum
