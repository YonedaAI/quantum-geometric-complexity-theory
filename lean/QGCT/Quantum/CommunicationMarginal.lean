module

public import QGCT.Quantum.Communication
public import QGCT.Quantum.SignedMoments

/-!
# Comparing received states with a common reference ensemble

For a message of dimension D, the probability of any positive test on a
received state is at most D times its value on the unnormalized product
of the identity message and the fixed private marginal. We work with
squared norms of linear tests, so no density matrix formalism is required.
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum

variable {A M B : Type*} [Fintype A] [Fintype M] [Fintype B] [DecidableEq M]

/-- Insert a private vector into a single message coordinate. -/
def atMessage (m : M) (v : EuclideanSpace ℂ B) : EuclideanSpace ℂ (M × B) :=
  WithLp.toLp 2 fun p => if p.1 = m then v p.2 else 0

lemma norm_atMessage_sq (m : M) (v : EuclideanSpace ℂ B) :
    ‖atMessage m v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sum_eq_single m]
  · simp [atMessage, EuclideanSpace.norm_sq_eq]
  · intro k _ hk
    simp [atMessage, hk]
  · simp

lemma inner_atMessage (v : EuclideanSpace ℂ (M × B)) (m : M) (u : EuclideanSpace ℂ B) :
    inner ℂ v (atMessage m u) = inner ℂ (messageSlice m v) u := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, sum_eq_single m]
  · simp [atMessage, PiLp.inner_apply]
    rfl
  · intro k _ hk
    simp [atMessage, hk]
  · simp

omit [DecidableEq M] in
lemma norm_slices_sq (v : EuclideanSpace ℂ (M × B)) :
    ∑ m, ‖messageSlice m v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

omit [DecidableEq M] in
lemma inner_slices (v w : EuclideanSpace ℂ (M × B)) :
    inner ℂ v w = ∑ m, inner ℂ (messageSlice m v) (messageSlice m w) := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type]
  rfl

omit [DecidableEq M] in
private lemma inner_slices_le (v w : EuclideanSpace ℂ (M × B)) :
    ‖inner ℂ v w‖ ^ 2 ≤
      Fintype.card M * ∑ m, ‖inner ℂ (messageSlice m v) (messageSlice m w)‖ ^ 2 := by
  let f (m : M) := inner ℂ (messageSlice m v) (messageSlice m w)
  rw [inner_slices]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ f) 2)
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : M => (1 : ℝ)) (fun m => ‖f m‖)

/-- Common reference branches. Their total weight is the message dimension. -/
def reference (w : A → EuclideanSpace ℂ (M × B)) (p : M × M × A) :
    EuclideanSpace ℂ (M × B) := atMessage p.1 (messageSlice p.2.1 (w p.2.2))

theorem reference_mass (w : A → EuclideanSpace ℂ (M × B)) (hw : ∑ a, ‖w a‖ ^ 2 = 1) :
    ∑ p, ‖reference w p‖ ^ 2 = (Fintype.card M : ℝ) := by
  have h : (∑ k, ∑ a, ‖messageSlice k (w a)‖ ^ 2) = 1 := by
    rw [sum_comm]
    simpa only [norm_slices_sq] using hw
  simp [Fintype.sum_prod_type, reference, norm_atMessage_sq, h]

theorem rankOne_reference_le (v w : A → EuclideanSpace ℂ (M × B))
    (h : ∀ u, marginalWeight v u = marginalWeight w u) (r : EuclideanSpace ℂ (M × B)) :
    (∑ a, ‖inner ℂ r (v a)‖ ^ 2) ≤
      Fintype.card M * ∑ p, ‖inner ℂ r (reference w p)‖ ^ 2 := by
  apply le_trans (sum_le_sum fun a _ => inner_slices_le r (v a))
  rw [← mul_sum, sum_comm]
  simp only [Fintype.sum_prod_type, reference, inner_atMessage]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun m _ => ?_
  change _ ≤ marginalWeight w (messageSlice m r)
  rw [← h, marginalWeight]
  exact single_le_sum
    (f := fun k => ∑ a, ‖inner ℂ (messageSlice m r) (messageSlice k (v a))‖ ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ m)

variable [DecidableEq B]

private lemma norm_sq_symmetric {T : Module.End ℂ (EuclideanSpace ℂ (M × B))}
    (hT : T.IsSymmetric) (v : EuclideanSpace ℂ (M × B)) :
    ‖T v‖ ^ 2 = ∑ i, ‖inner ℂ (T (EuclideanSpace.single i 1)) v‖ ^ 2 := by
  simp only [hT _ v, EuclideanSpace.inner_single_left, map_one, one_mul, EuclideanSpace.norm_sq_eq]

/-- A symmetric linear test on any encoding is controlled by the same
reference ensemble, including when the test itself depends on the encoding. -/
theorem reference_dominates (v w : A → EuclideanSpace ℂ (M × B))
    (h : ∀ u, marginalWeight v u = marginalWeight w u)
    {T : Module.End ℂ (EuclideanSpace ℂ (M × B))} (hT : T.IsSymmetric) :
    (∑ a, ‖T (v a)‖ ^ 2) ≤ Fintype.card M * ∑ p, ‖T (reference w p)‖ ^ 2 := by
  simp only [norm_sq_symmetric hT]
  rw [sum_comm, sum_comm (γ := M × M × A), mul_sum]
  exact sum_le_sum fun i _ => rankOne_reference_le v w h _

/-- A random sum of observables tested on input-dependent, potentially
entangled encodings. The extra factor is the square of the message dimension,
independent of the private registers. -/
theorem entangled_moment_upper {I : Type*} [Fintype I] [DecidableEq I]
    (v : (I → Bool) → A → EuclideanSpace ℂ (M × B))
    (w : A → EuclideanSpace ℂ (M × B)) (hw : ∑ a, ‖w a‖ ^ 2 = 1)
    (hm : ∀ d u, marginalWeight (v d) u = marginalWeight w u)
    {T : I → Module.End ℂ (EuclideanSpace ℂ (M × B))}
    (hT : ∀ i, (T i).IsSymmetric) (hc : ∀ i x, ‖T i x‖ ≤ ‖x‖) (k : ℕ) :
    (∑ d, ∑ a, ‖(signedSum T d ^ k) (v d a)‖ ^ 2) ≤
      Fintype.card (I → Bool) * (Fintype.card M : ℝ) ^ 2 *
        ((k : ℝ) * Fintype.card I) ^ k := by
  apply le_trans (sum_le_sum (fun d _ =>
    reference_dominates (v d) w (hm d) ((signedSum_symmetric hT d).pow k)))
  rw [← mul_sum, sum_comm]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun p _ => signedSum_moment hT hc (reference w p) k) (by positivity))
  rw [← mul_sum, reference_mass w hw]
  exact le_of_eq (by ring)

omit [Fintype A] [Fintype M] [Fintype B] [DecidableEq B] in
private lemma reference_of_unique [Unique M] (w : A → EuclideanSpace ℂ (M × B))
    (m k : M) (a : A) : reference w (m, k, a) = w a := by
  ext ⟨l, b⟩
  simp only [reference, atMessage, WithLp.ofLp_toLp, Subsingleton.elim l m, ↓reduceIte,
    Subsingleton.elim k m]
  rfl

/-- In the absence of a message even the value of each squared norm is fixed. -/
theorem no_message_norm_eq [Unique M] (v w : A → EuclideanSpace ℂ (M × B))
    (h : ∀ u, marginalWeight v u = marginalWeight w u)
    {T : Module.End ℂ (EuclideanSpace ℂ (M × B))} (hT : T.IsSymmetric) :
    (∑ a, ‖T (v a)‖ ^ 2) = ∑ a, ‖T (w a)‖ ^ 2 := by
  apply le_antisymm
  · simpa [Fintype.sum_prod_type, reference_of_unique] using reference_dominates v w h hT
  · simpa [Fintype.sum_prod_type, reference_of_unique] using
      reference_dominates w v (fun u => (h u).symm) hT

/-- No signalling without a message, expressed for any symmetric observable. -/
theorem no_message_prob_eq [Unique M] (v w : A → EuclideanSpace ℂ (M × B))
    (h : ∀ u, marginalWeight v u = marginalWeight w u)
    {T : Module.End ℂ (EuclideanSpace ℂ (M × B))} (hT : T.IsSymmetric) :
    (∑ a, prob T (v a)) = ∑ a, prob T (w a) := by
  have ha := no_message_norm_eq v w h (LinearMap.IsSymmetric.one.add hT)
  have hs := no_message_norm_eq v w h (LinearMap.IsSymmetric.one.sub hT)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self,
    norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), sum_add_distrib, sum_sub_distrib,
    RCLike.re_to_complex, ← mul_sum] at ha hs
  unfold prob
  linarith

end QGCT.Quantum
