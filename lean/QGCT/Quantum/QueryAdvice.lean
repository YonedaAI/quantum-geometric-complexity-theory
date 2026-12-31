module

public import QGCT.Quantum.QuerySearch

/-!
# Search with quantum advice

An arbitrary unit vector may encode the instance. A common linear isometry
prepares the working state from it. We compare each input-dependent vector with
all computational basis advice states, then apply the input-independent search
bound once per basis label. No restriction is placed on how advice is chosen.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate
open Cslib.Quantum (POVM ket norm_ket)

namespace QGCT.Quantum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma prob_deviation (A : Module.End ℂ H) (x y : H) (c : ℂ) :
    prob A (x - conj c • y) = prob A x - (inner ℂ (c • x) (A y)).re -
      (inner ℂ y (A (c • x))).re + ‖c‖ ^ 2 * prob A y := by
  simp only [prob, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, starRingEnd_self_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Positivity bounds any normalized coherent combination by the unweighted
sum of its component quadratic forms. Orthogonality is unnecessary. -/
theorem prob_superposition_le {L : Type*} [Fintype L] (A : Module.End ℂ H) (hA : IsEffect A)
    (x : L → H) (c : L → ℂ) (hc : ∑ l, ‖c l‖ ^ 2 = 1) :
    prob A (∑ l, c l • x l) ≤ ∑ l, prob A (x l) := by
  let y := ∑ l, c l • x l
  have h := sum_nonneg (s := univ) fun l _ => (hA (x l - conj (c l) • y)).1
  simp_rw [prob_deviation] at h
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, hc, one_mul,
    ← Complex.re_sum, ← Complex.re_sum, ← sum_inner, ← inner_sum, ← map_sum] at h
  change (0 : ℝ) ≤ (∑ l, prob A (x l)) - prob A y - prob A y + prob A y at h
  change prob A y ≤ _
  linarith only [h]

lemma queryRun_sum {L : Type*} [Fintype L] (x : L → H) (c : L → ℂ)
    (U : ℕ → H ≃ₗᵢ[ℂ] H) (O : H ≃ₗᵢ[ℂ] H) (T : ℕ) :
    queryRun (∑ l, c l • x l) U O T = ∑ l, c l • queryRun (x l) U O T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [queryRun, ih]
    simp only [map_sum, map_smul, queryRun]

variable {L : Type*} [Fintype L] [DecidableEq L]

lemma queryRun_advice_le (A : Module.End ℂ H) (hA : IsEffect A)
    (prepare : EuclideanSpace ℂ L →ₗᵢ[ℂ] H) (ψ : EuclideanSpace ℂ L) (hψ : ‖ψ‖ = 1)
    (U : ℕ → H ≃ₗᵢ[ℂ] H) (O : H ≃ₗᵢ[ℂ] H) (T : ℕ) :
    prob A (queryRun (prepare ψ) U O T) ≤
      ∑ l, prob A (queryRun (prepare (ket l)) U O T) := by
  have h : ∑ l, ψ l • prepare (ket l) = prepare ψ := by
    have hh := (EuclideanSpace.basisFun L ℂ).sum_repr ψ
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hh
    simpa only [ket, map_sum, map_smul] using congrArg prepare hh
  have hc : ∑ l, ‖ψ l‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  rw [← h, queryRun_sum]
  exact prob_superposition_le A hA _ _ hc

variable {I X Z : Type*} [Fintype I] [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]

/-- Search from arbitrary instance-dependent pure advice of dimension `|L|`.
Choosing `L = Fin m → Bool` allows `m` qubits of advice, including classical
advice as the computational basis case. -/
theorem advice_search_bound (M : POVM X ((X × Z) × Bool))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (g : I → X → Bool) (κ : ℝ) (hκ : ∀ a, hitMass w g a ≤ κ)
    (prepare : EuclideanSpace ℂ L →ₗᵢ[ℂ] QuerySpace X Z)
    (ψ : I → EuclideanSpace ℂ L) (hψ : ∀ i, ‖ψ i‖ = 1)
    (U : ℕ → QuerySpace X Z ≃ₗᵢ[ℂ] QuerySpace X Z) (T : ℕ) :
    (∑ i, w i * prob (searchEffect M (g i))
      (queryRun (prepare (ψ i)) U (bitOracle Z (g i)) T)) ≤
        Fintype.card L * (2 * (T : ℝ) + 1) ^ 2 * κ := by
  let p (i : I) (l : L) := prob (searchEffect M (g i))
    (queryRun (prepare (ket l)) U (bitOracle Z (g i)) T)
  calc
    _ ≤ ∑ i, w i * ∑ l, p i l := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left
        (queryRun_advice_le _ (searchEffect_isEffect M (g i)) prepare (ψ i) (hψ i) U _ T) (hw i)
    _ = ∑ l, ∑ i, w i * p i l := by simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑ _ : L, (2 * (T : ℝ) + 1) ^ 2 * κ :=
      sum_le_sum fun l _ => weighted_search_bound M w hw g κ hκ (prepare (ket l))
        (by rw [LinearIsometry.norm_map, norm_ket]) U T
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

omit [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X] [Fintype I] in
/-- A digest that determines a nonempty marked set permits a fixed decoder
with no queries. This does not bound the computation needed to decode it. -/
theorem exists_decoder [Nonempty X] (g : I → X → Bool) (e : I → L)
    (hne : ∀ i, ∃ a, g i a = true) (he : ∀ i j, e i = e j → g i = g j) :
    ∃ decode : L → X, ∀ i, g i (decode (e i)) = true := by
  classical
  have h (l : L) : ∃ a, ∀ i, e i = l → g i a = true := by
    by_cases hl : ∃ j, e j = l
    · obtain ⟨j, hj⟩ := hl
      obtain ⟨a, ha⟩ := hne j
      exact ⟨a, fun i hi => by rw [he i j (hi.trans hj.symm), ha]⟩
    · exact ⟨Classical.arbitrary X, fun i hi => (hl ⟨i, hi⟩).elim⟩
  choose decode hd using h
  exact ⟨decode, fun i => hd _ i rfl⟩

omit [DecidableEq L] [Fintype X] [DecidableEq X] in
/-- With complete descriptions the dimension factor already makes the
advice-search upper bound at least one, even for zero queries. -/
theorem encoding_hitMass_barrier [Nonempty X] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw₁ : ∑ i, w i = 1) (g : I → X → Bool) (κ : ℝ) (hκ : ∀ a, hitMass w g a ≤ κ)
    (e : I → L) (hne : ∀ i, ∃ a, g i a = true) (he : ∀ i j, e i = e j → g i = g j) :
    1 ≤ Fintype.card L * κ := by
  obtain ⟨decode, hd⟩ := exists_decoder g e hne he
  calc
    1 = ∑ i, w i := hw₁.symm
    _ ≤ ∑ i, ∑ l, if g i (decode l) then w i else 0 := by
      refine sum_le_sum fun i _ => ?_
      have h : (if g i (decode (e i)) then w i else 0) = w i := by simp [hd]
      exact h.ge.trans (single_le_sum (f := fun l => if g i (decode l) then w i else 0)
        (fun _ _ => by split <;> simp [hw]) (mem_univ _))
    _ = ∑ l, hitMass w g (decode l) := sum_comm
    _ ≤ ∑ _ : L, κ := sum_le_sum fun _ _ => hκ _
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end QGCT.Quantum
