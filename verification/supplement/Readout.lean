module

public import QGCT.NameGrowth.Price
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Parity readout with a known question

An orthogonal sign experiment may contain questions whose answer is
known independently of the encoded item. We charge these questions
at their full response in the second moment. This gives an explicit
strict improvement to the dimension bound at every imperfect nonnegative
bias on a nonempty input ensemble.

For two input bits the three nonconstant parities belong to the setting
of Vaisakh M et al., Mutually Unbiased Balanced Functions & Generalized
Random Access Codes, Theorem 2, https://arxiv.org/abs/2105.03932.
The present convention samples all four questions including the constant.
We give both exact optima and stability bounds in that convention.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical ComplexOrder RealInnerProductSpace

namespace QGCT.NameGrowth

section

open Matrix

open scoped MatrixOrder in
/-- The signed two-outcome response lies in the unit interval in absolute
value on each individual state. -/
theorem response_interval {D : Type*} [Fintype D] [DecidableEq D]
    {ρ P : Matrix D D ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hP : P.PosSemidef) (hPc : (1 - P).PosSemidef) :
    |2 * (ρ * P).trace.re - 1| ≤ 1 := by
  obtain ⟨X,hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  have hpos (A : Matrix D D ℂ) (ha : A.PosSemidef) : 0 ≤ (ρ * A).trace.re := by
    rw [hX,Matrix.star_eq_conjTranspose,Matrix.mul_assoc,Matrix.trace_mul_comm]
    exact (Complex.nonneg_iff.mp (ha.mul_mul_conjTranspose_same X).trace_nonneg).1
  have hp := hpos P hP
  have hc := hpos (1-P) hPc
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,Complex.sub_re,ht,Complex.one_re] at hc
  rw [abs_le]
  constructor <;> linarith only [hp,hc]

theorem always_yes (D : Type*) [Fintype D] [DecidableEq D] :
    (1 : Matrix D D ℂ).PosSemidef ∧ (1 - (1 : Matrix D D ℂ)).PosSemidef := by
  rw [sub_self]
  exact ⟨PosSemidef.one,PosSemidef.zero⟩

end

section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- A pointwise Cauchy–Schwarz bound followed by the exact column
energy identity. There is no averaging or sign assumption on w. -/
theorem observable_second {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : J → I → ℝ) (u : I → E) (v : J → E) {d : ℝ}
    (hz : ∀ i i', ∑ j, z j i * z j i' = if i = i' then (Fintype.card J : ℝ) else 0)
    (hv : ∀ j, ‖v j‖^2 ≤ d) (w : I → ℝ) :
    (∑ j, (∑ i, w i * z j i * ⟪u i, v j⟫)^2) ≤
      (Fintype.card J : ℝ) * (∑ i, (w i)^2 * ‖u i‖^2) * d := by
  let U (i : I) := w i • u i
  let W (j : J) := ∑ i, z j i • U i
  have he (j : J) : (∑ i, w i * z j i * ⟪u i, v j⟫) = ⟪W j, v j⟫ := by
    simp only [W,U,sum_inner]
    apply sum_congr rfl
    intro i _
    rw [real_inner_smul_left,real_inner_smul_left,mul_comm (w i),mul_assoc]
  have hc (j : J) : ⟪W j,v j⟫^2 ≤ ‖W j‖^2 * d := by
    have hh := real_inner_mul_inner_self_le (W j) (v j)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
    rw [sq]
    exact hh.trans (mul_le_mul_of_nonneg_left (hv j) (sq_nonneg _))
  have hw : ∑ j, ‖W j‖^2 = (Fintype.card J : ℝ) * (∑ i, (w i)^2 * ‖u i‖^2) := by
    simpa only [W,U,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] using observable_energy z U hz
  simp only [he]
  exact (sum_le_sum (fun j _ => hc j)).trans_eq (by rw [← sum_mul,hw])

/-- In a direct sum the tested vector occupies its own label block,
while a complete row of measurements has the sum of the block budgets. -/
theorem colored_second {E : K → Type*} [∀ k, NormedAddCommGroup (E k)]
    [∀ k, InnerProductSpace ℝ (E k)] (z : J → I → ℝ) (label : I → K)
    (u : ∀ i, E (label i)) (v : J → ∀ k, E k) {d : K → ℝ}
    (hz : ∀ i i', ∑ j, z j i * z j i' = if i = i' then (Fintype.card J : ℝ) else 0)
    (hv : ∀ j k, ‖v j k‖^2 ≤ d k) (w : I → ℝ) :
    (∑ j, (∑ i, w i * z j i * ⟪u i, v j (label i)⟫)^2) ≤
      (Fintype.card J : ℝ) * (∑ i, (w i)^2 * ‖u i‖^2) * (∑ k, d k) := by
  let U (i : I) : PiLp 2 E := PiLp.single 2 (label i) (u i)
  let V (j : J) : PiLp 2 E := WithLp.toLp 2 (v j)
  have he (i : I) (j : J) : ⟪U i, V j⟫ = ⟪u i, v j (label i)⟫ := by
    rw [PiLp.inner_apply,Fintype.sum_eq_single (label i)]
    · simp only [U,V,PiLp.single_eq_same]
    intro k hk
    simp only [U,PiLp.single_eq_of_ne _ hk,inner_zero_left]
  have hn (i : I) : ‖U i‖ = ‖u i‖ := PiLp.norm_single 2 E _ _
  have hh (j : J) : ‖V j‖^2 ≤ ∑ k, d k := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact sum_le_sum fun k _ => hv j k
  simpa only [he,hn] using observable_second z U V hz hh w

/-- The stronger form discounts each squared weight by the purity of
its encoded state. This can be strictly smaller for mixed encodings. -/
theorem memory_second_purity (z : J → I → ℝ)
    (hz : ∀ i i', ∑ j, z j i * z j i' = if i = i' then (Fintype.card J : ℝ) else 0)
    (label : I → K) (D : K → Type*) [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)]
    (ρ : ∀ i, Matrix (D (label i)) (D (label i)) ℂ)
    (P : J → ∀ k, Matrix (D k) (D k) ℂ)
    (hρ : ∀ i, (ρ i).PosSemidef ∧ (ρ i).trace = 1)
    (hP : ∀ j k, (P j k).PosSemidef ∧ (1 - P j k).PosSemidef)
    (w : I → ℝ) :
    (∑ j, (∑ i, w i * z j i * (2 * (ρ i * P j (label i)).trace.re - 1))^2) ≤
      (Fintype.card J : ℝ) * (∑ i, (w i)^2 * (ρ i * ρ i).trace.re) *
        ((∑ k, Fintype.card (D k) : ℕ) : ℝ) := by
  have he (i : I) (j : J) :
      ⟪vec (ρ i),vec (2 * P j (label i) - 1)⟫ = 2 * (ρ i * P j (label i)).trace.re - 1 :=
    effect_inner (hρ i).1 (hρ i).2 _
  have hn (i : I) : ‖vec (ρ i)‖^2 = (ρ i * ρ i).trace.re := by
    rw [vec_norm_sq,(hρ i).1.isHermitian.eq]
  have hh := colored_second (E:=fun k => EuclideanSpace ℂ (D k × D k)) z label
    (fun i => vec (ρ i)) (fun j k => vec (2 * P j k - 1)) hz
    (d:=fun k => (Fintype.card (D k) : ℝ))
    (fun j k => effect_norm (hP j k).1 (hP j k).2) w
  simpa only [he,hn,Nat.cast_sum] using hh

/-- The weighted second moment of the signed responses costs at most
the sum of the register dimensions times the squared input norm and
the number of queries. Weights may be negative, and J may be empty. -/
theorem memory_second (z : J → I → ℝ)
    (hz : ∀ i i', ∑ j, z j i * z j i' = if i = i' then (Fintype.card J : ℝ) else 0)
    (label : I → K) (D : K → Type*) [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)]
    (ρ : ∀ i, Matrix (D (label i)) (D (label i)) ℂ)
    (P : J → ∀ k, Matrix (D k) (D k) ℂ)
    (hρ : ∀ i, (ρ i).PosSemidef ∧ (ρ i).trace = 1)
    (hP : ∀ j k, (P j k).PosSemidef ∧ (1 - P j k).PosSemidef)
    (w : I → ℝ) :
    (∑ j, (∑ i, w i * z j i * (2 * (ρ i * P j (label i)).trace.re - 1))^2) ≤
      (Fintype.card J : ℝ) * (∑ i, (w i)^2) * ((∑ k, Fintype.card (D k) : ℕ) : ℝ) := by
  have ht (i : I) : (ρ i * ρ i).trace.re ≤ 1 := by
    have hn := state_norm (hρ i).1 (hρ i).2
    rw [vec_norm_sq,(hρ i).1.isHermitian.eq] at hn
    exact hn
  refine (memory_second_purity z hz label D ρ P hρ hP w).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (sq_nonneg _) (ht i)

end

section Dispersion

variable {J : Type*} [Fintype J]

/-- Constant questions consume part of the second moment at any chosen
center. The parameter can be optimized independently of the encoder. -/
theorem anchored_moment (R : J → ℝ) (A : Finset J)
    {W m B x : ℝ} (hA : ∀ j ∈ A, R j = W)
    (hm : m ≤ ∑ j, R j) (hB : ∑ j, R j ^ 2 ≤ B) (hx : 0 ≤ x) :
    (A.card : ℝ) * (W-x)^2 + 2*x*m ≤ B + (Fintype.card J : ℝ)*x^2 := by
  have hl : (A.card : ℝ) * (W-x)^2 ≤ ∑ j, (R j-x)^2 := by
    calc
      _ = ∑ _j ∈ A, (W-x)^2 := by simp
      _ = ∑ j ∈ A, (R j-x)^2 := sum_congr rfl fun j hj => by rw [hA j hj]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have he : (∑ j, (R j-x)^2) =
      (∑ j, R j^2) - 2*x*(∑ j, R j) + (Fintype.card J : ℝ)*x^2 := by
    simp only [mul_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_sub_distrib,
      ← sum_add_distrib]
    apply sum_congr rfl
    intros
    ring
  linarith only [hl, he, hB, mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*x by positivity)]

end Dispersion

section Anchors

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- Questions in A have a known positive answer on every item. A receiver
can set their effect to the identity, which only helps the mean score.
The bound does not require normalized weights or equal-size registers. -/
theorem weighted_anchors (z : J → I → ℝ)
    (hz : ∀ i i', ∑ j, z j i * z j i' = if i = i' then (Fintype.card J : ℝ) else 0)
    (label : I → K) (D : K → Type*) [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)]
    (ρ : ∀ i, Matrix (D (label i)) (D (label i)) ℂ)
    (P : J → ∀ k, Matrix (D k) (D k) ℂ)
    (hρ : ∀ i, (ρ i).PosSemidef ∧ (ρ i).trace = 1)
    (hP : ∀ j k, (P j k).PosSemidef ∧ (1 - P j k).PosSemidef)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (A : Finset J) (hA : ∀ j ∈ A, ∀ i, z j i = 1)
    {m : ℝ} (h : m ≤ ∑ j, ∑ i, w i * z j i * (2 * (ρ i * P j (label i)).trace.re - 1))
    (x : ℝ) (hx : 0 ≤ x) :
    (A.card : ℝ) * ((∑ i, w i)-x)^2 + 2*x*m ≤
      (Fintype.card J : ℝ) * (∑ i, (w i)^2) * ((∑ k, Fintype.card (D k) : ℕ) : ℝ)
        + (Fintype.card J : ℝ) * x^2 := by
  let Q (j : J) (k : K) : Matrix (D k) (D k) ℂ := if j ∈ A then 1 else P j k
  have hQ (j : J) (k : K) : (Q j k).PosSemidef ∧ (1 - Q j k).PosSemidef := by
    unfold Q
    split
    · exact always_yes (D k)
    · exact hP j k
  let R (j : J) := ∑ i, w i * z j i * (2 * (ρ i * Q j (label i)).trace.re - 1)
  have ha (j : J) (hj : j ∈ A) : R j = ∑ i, w i := by
    apply sum_congr rfl
    intro i _
    simp only [Q,ite_eq_left hj,hA j hj i,Matrix.mul_one,(hρ i).2,Complex.one_re]
    ring
  refine anchored_moment R A ha (h.trans ?_) (memory_second z hz label D ρ Q hρ hQ w) hx
  apply sum_le_sum
  intro j _
  by_cases hj : j ∈ A
  · rw [ha j hj]
    apply sum_le_sum
    intro i _
    rw [hA j hj i,mul_one]
    have hc := response_interval (hρ i).1 (hρ i).2 (hP j (label i)).1 (hP j (label i)).2
    exact mul_le_of_le_one_right (hw i) ((le_abs_self _).trans hc)
  · simp only [R,Q,ite_eq_right hj,le_refl]

/-- The second term remains positive at any imperfect bias. For probability
weights the coefficient of the dimension is the collision probability. -/
theorem weighted_gap (z : J → I → ℝ)
    (hz : ∀ i i', ∑ j, z j i * z j i' = if i = i' then (Fintype.card J : ℝ) else 0)
    (label : I → K) (D : K → Type*) [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)]
    (ρ : ∀ i, Matrix (D (label i)) (D (label i)) ℂ)
    (P : J → ∀ k, Matrix (D k) (D k) ℂ)
    (hρ : ∀ i, (ρ i).PosSemidef ∧ (ρ i).trace = 1)
    (hP : ∀ j k, (P j k).PosSemidef ∧ (1 - P j k).PosSemidef)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (A : Finset J) (hA : ∀ j ∈ A, ∀ i, z j i = 1)
    {b : ℝ} (hb : 0 ≤ b)
    (h : b * (∑ i, w i) * Fintype.card J ≤
      ∑ j, ∑ i, w i * z j i * (2 * (ρ i * P j (label i)).trace.re - 1)) :
    ((Fintype.card J : ℝ)*b^2 + A.card*(1-b)^2) * (∑ i, w i)^2 ≤
      (Fintype.card J : ℝ) * (∑ i, (w i)^2) * ((∑ k, Fintype.card (D k) : ℕ) : ℝ) := by
  have ha := weighted_anchors z hz label D ρ P hρ hP w hw A hA h (b * (∑ i, w i))
    (mul_nonneg hb (sum_nonneg fun i _ => hw i))
  linarith only [ha]

end Anchors

section Price

variable {I J : Type} [Fintype I] [Fintype J]

/-- A single constant question suffices. No division by the number of rows
or by the number of items is needed. -/
theorem constant_cost {z : J → I → ℝ}
    (hz : ∀ i i', ∑ j, z j i * z j i' = if i = i' then (Fintype.card J : ℝ) else 0)
    (q : J) (hq : ∀ i, z q i = 1) {b : ℝ} (hb : 0 ≤ b) {n : ℕ} (hn : n ∈ costs z b) :
    ((Fintype.card J : ℝ)*b^2 + (1-b)^2) * Fintype.card I ≤ (Fintype.card J : ℝ) * n := by
  rcases isEmpty_or_nonempty I with hI | hI
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, mul_zero]
    positivity
  obtain ⟨A,inst,l,D,hf,hd,ρ,P,hρ,hP,h,rfl⟩ := hn
  have ha := weighted_gap z hz l D ρ P hρ hP (fun _ => 1) (fun _ => zero_le_one)
    {q} (fun j hj i => by simpa only [mem_singleton.mp hj] using hq i)
    hb (by simpa using h)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,one_pow,card_singleton,
    Nat.cast_one,one_mul] at ha
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (Fintype.card_pos (α:=I)) : (0:ℝ) < _)
  linarith only [ha]

/-- Optimize the center when the target bias exceeds the fraction of
constant rows. The multiplied form keeps the argument in real arithmetic. -/
theorem optimize_center {T k b W B : ℝ} (ht : 0 < T) (hk : k < T)
    (hb : k ≤ T*b) (hw : 0 ≤ W)
    (h : ∀ x : ℝ, 0 ≤ x → k*(W-x)^2 + 2*x*(b*W*T) ≤ T*B + T*x^2) :
    ((T-k)*b^2 + k*(1-b)^2)*W^2 ≤ (T-k)*B := by
  let x := ((T*b-k)*W)/(T-k)
  have hp : 0 < T-k := sub_pos.mpr hk
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (sub_nonneg.mpr hb) hw) hp.le
  have he : (T-k)*x - (T*b-k)*W = 0 := by
    rw [sub_eq_zero]
    exact mul_div_cancel₀ _ hp.ne'
  have hsq := congrArg (fun y : ℝ => y^2) he
  apply le_of_mul_le_mul_left _ ht
  linarith only [hsq, mul_le_mul_of_nonneg_left (h x hx) hp.le]

theorem constant_optimum {z : J → I → ℝ}
    (hz : ∀ i i', ∑ j, z j i * z j i' = if i = i' then (Fintype.card J : ℝ) else 0)
    (q : J) (hq : ∀ i, z q i = 1)
    {b : ℝ} (ht : 1 < (Fintype.card J : ℝ)) (hb : 1 ≤ (Fintype.card J : ℝ)*b)
    {n : ℕ} (hn : n ∈ costs z b) :
    (((Fintype.card J : ℝ)-1)*b^2 + (1-b)^2) * Fintype.card I ≤
      ((Fintype.card J : ℝ)-1) * n := by
  rcases isEmpty_or_nonempty I with hI | hI
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, mul_zero]
    exact mul_nonneg (sub_nonneg.mpr ht.le) (Nat.cast_nonneg _)
  obtain ⟨A,inst,l,D,hf,hd,ρ,P,hρ,hP,h,rfl⟩ := hn
  let d := ((∑ k, Fintype.card (D k) : ℕ) : ℝ)
  have ha := optimize_center (W:=Fintype.card I) (B:=Fintype.card I * d)
    (zero_lt_one.trans ht) ht hb (Nat.cast_nonneg _)
  have hopt := ha (fun x hx => by
    have hv := weighted_anchors z hz l D ρ P hρ hP (fun _ => 1) (fun _ => zero_le_one)
      {q} (fun j hj i => by simpa only [mem_singleton.mp hj] using hq i)
      (m:= b * Fintype.card I * Fintype.card J) (by simpa using h) x hx
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,one_pow,card_singleton,
      Nat.cast_one,one_mul,mul_assoc,d] using hv)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (Fintype.card_pos (α:=I)) : (0:ℝ) < _)
  unfold d at hopt
  linarith only [hopt]

/-- Uniform random parities always include the empty question. -/
theorem price_anchored (F : Finset (Finset ℕ)) {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) :
    let T : ℝ := Fintype.card (↥(alphabet F) → Bool)
    (T * b^2 + (1-b)^2) * F.card ≤ T * price F b := by
  simpa only [Fintype.card_coe] using
    constant_cost (z:=paritySign F) (fun i i' => by
      by_cases he : i = i' <;> simpa [he] using parity_orthogonal F i i')
      (fun _ => false) (fun i => by simp [paritySign]) hb (price_spec F hu).1

/-- At any imperfect nonnegative bias the dimension exceeds b² times
the number of supports. This applies even when b²N is an integer. -/
theorem price_strict {F : Finset (Finset ℕ)} (hf : F.Nonempty) {b : ℝ}
    (hb : 0 ≤ b) (hu : b < 1) :
    b^2 * F.card < (price F b : ℝ) := by
  have h := price_anchored F hb hu.le
  dsimp only at h
  have hx : 0 < (1-b)^2 * (F.card:ℝ) :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hu)) (Nat.cast_pos.mpr (card_pos.mpr hf))
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg
    (Fintype.card (↥(alphabet F) → Bool)) : (0:ℝ) ≤ _)
  linarith only [hx,h]

theorem grid_example {F : Finset (Finset ℕ)} (hf : F.card = 256) :
    17 ≤ price F (1/4) ∧ 65 ≤ price F (1/2) ∧
    145 ≤ price F (3/4) ∧ price F 1 = 256 := by
  have hn : F.Nonempty := card_pos.mp (by omega)
  have h₁ := price_strict hn (b:=1/4) (by norm_num) (by norm_num)
  have h₂ := price_strict hn (b:=1/2) (by norm_num) (by norm_num)
  have h₃ := price_strict hn (b:=3/4) (by norm_num) (by norm_num)
  norm_num [hf] at h₁ h₂ h₃
  refine ⟨?_,?_,?_,(price_one F).trans hf⟩
  · exact_mod_cast h₁
  · exact_mod_cast h₂
  · exact_mod_cast h₃

end Price

namespace TwoBits

abbrev Pair := Bool × Bool

def chip (i : Bool) : ℝ := if i then -1 else 1

def walsh (q i : Pair) : ℝ := chip (q.1 && i.1) * chip (q.2 && i.2)

/-- The parity table on two variables includes the empty question and
three coordinate directions on the tetrahedron. -/
theorem walsh_orthogonal (i i' : Pair) : ∑ q, walsh q i * walsh q i' =
    if i = i' then (Fintype.card Pair : ℝ) else 0 := by
  rcases i with ⟨x,y⟩
  rcases i' with ⟨x',y'⟩
  cases x <;> cases y <;> cases x' <;> cases y' <;>
    norm_num [Pair,Fintype.sum_prod_type,Fintype.sum_bool,walsh,chip,Fintype.card_prod]

theorem constant_row (i : Pair) : walsh (false,false) i = 1 := by
  simp [walsh,chip]

/-- With four equiprobable inputs and four parities, dimension two
bounds the bias by (1 + √3)/4 for every classically labelled encoder. -/
theorem dimension_two_upper {b : ℝ} {n : ℕ} (hc : n ≤ 2) (hn : n ∈ costs walsh b) :
    b ≤ (1+Real.sqrt 3)/4 := by
  by_cases hb : 1 ≤ 4*b
  · have hu := constant_optimum (z:=walsh) (fun i i' => by
      by_cases he : i = i' <;> simpa [he] using walsh_orthogonal i i') (false,false) constant_row
      (by norm_num [Pair,Fintype.card_prod]) (by simpa [Pair,Fintype.card_prod] using hb) hn
    norm_num [Pair,Fintype.card_prod] at hu
    have hh : (4*b-1)^2 ≤ (Real.sqrt 3)^2 := by
      rw [Real.sq_sqrt (by norm_num)]
      linarith only [hu, (show (n:ℝ) ≤ 2 by exact_mod_cast hc)]
    have hq := le_of_sq_le_sq hh (Real.sqrt_nonneg _)
    linarith only [hq]
  linarith only [hb,Real.sqrt_nonneg 3]

/-- At the optimum both constant terms matter. The earlier b²N bound
alone would still permit a larger bias. -/
theorem upper_improves : ((1+Real.sqrt 3)/4)^2 * 4 < 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have ht : Real.sqrt 3 < 2 := by nlinarith only [hs]
  linarith only [hs,ht]

section

open Matrix

lemma chip_sq (i : Bool) : (chip i)^2 = 1 := by
  cases i <;> norm_num [chip]

lemma walsh_sq (q i : Pair) : (walsh q i)^2 = 1 := by
  rw [walsh,mul_pow,chip_sq,chip_sq,one_mul]

abbrev Qubit := Matrix Bool Bool ℂ

/-- Matrix in the ordered basis false, true, with the three real Bloch
coordinates in the usual X, Y, Z order. -/
def bloch (x y z : ℝ) : Qubit := Matrix.of fun
  | false, false => ⟨(1+z)/2,0⟩
  | false, true  => ⟨x/2,-(y/2)⟩
  | true, false  => ⟨x/2,y/2⟩
  | true, true   => ⟨(1-z)/2,0⟩

lemma bloch_trace (x y z : ℝ) : (bloch x y z).trace = 1 := by
  apply Complex.ext <;> simp [Matrix.trace,bloch]
  ring

lemma bloch_star (x y z : ℝ) : (bloch x y z)ᴴ = bloch x y z := by
  apply Matrix.ext; intro i j
  apply Complex.ext <;> cases i <;> cases j <;> simp [bloch]

lemma bloch_project {x y z : ℝ} (h : x^2 + y^2 + z^2 = 1) :
    bloch x y z * bloch x y z = bloch x y z := by
  apply Matrix.ext; intro i j
  apply Complex.ext <;> cases i <;> cases j <;>
    simp [Matrix.mul_apply,bloch] <;> linarith only [h]

lemma bloch_effect {x y z : ℝ} (h : x^2 + y^2 + z^2 = 1) :
    (bloch x y z).PosSemidef ∧ (1 - bloch x y z).PosSemidef := by
  have hp := posSemidef_conjTranspose_mul_self (bloch x y z)
  have hn := posSemidef_conjTranspose_mul_self (1 - bloch x y z)
  rw [bloch_star,bloch_project h] at hp
  rw [conjTranspose_sub,conjTranspose_one,bloch_star,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,bloch_project h,sub_self,sub_zero] at hn
  exact ⟨hp,hn⟩

theorem bloch_response (x y z a b c : ℝ) :
    2 * (bloch x y z * bloch a b c).trace.re - 1 = x*a + y*b + z*c := by
  simp [Matrix.trace,Matrix.mul_apply,bloch]
  ring

/-- Each Bloch coordinate has magnitude 1/√3. -/
def amplitude : ℝ := Real.sqrt 3 / 3

lemma amplitude_eq : amplitude = 1 / Real.sqrt 3 := by
  rw [amplitude,div_eq_div_iff (by norm_num) (by positivity),
    Real.mul_self_sqrt (by norm_num),one_mul]

lemma amplitude_sq : amplitude^2 = 1/3 := by
  rw [amplitude,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

def state (i : Pair) : Qubit :=
  bloch (chip i.1 * amplitude) (chip i.2 * amplitude) (chip i.1 * chip i.2 * amplitude)

theorem state_valid (i : Pair) : (state i).PosSemidef ∧ (state i).trace = 1 := by
  unfold state
  refine ⟨(bloch_effect ?_).1,bloch_trace _ _ _⟩
  simp only [mul_pow,chip_sq,one_mul,amplitude_sq]
  norm_num

private lemma opposite {a b : Bool} (h : a ≠ b) : 1 + chip a * chip b = 0 := by
  cases a <;> cases b <;> norm_num [chip] at *

/-- Distinct states have the same overlap, as required for a regular
tetrahedron on the Bloch sphere. -/
theorem state_overlap {i j : Pair} (h : i ≠ j) :
    (state i * state j).trace.re = 1/3 := by
  have hz : (1 + chip i.1 * chip j.1) * (1 + chip i.2 * chip j.2) = 0 := by
    by_cases he : i.1 = j.1
    · have hn : i.2 ≠ j.2 := fun hh => h (Prod.ext he hh)
      rw [opposite hn,mul_zero]
    rw [opposite he,zero_mul]
  have hw := congrArg (fun v : ℝ => v * amplitude^2) hz
  have hr := bloch_response (chip i.1 * amplitude) (chip i.2 * amplitude)
    (chip i.1 * chip i.2 * amplitude) (chip j.1 * amplitude) (chip j.2 * amplitude)
    (chip j.1 * chip j.2 * amplitude)
  unfold state
  linarith only [hr,hw,amplitude_sq]

def test : Pair → Qubit
  | (false,false) => 1
  | (true,false) => bloch 1 0 0
  | (false,true) => bloch 0 1 0
  | (true,true) => bloch 0 0 1

theorem test_valid (q : Pair) : (test q).PosSemidef ∧ (1 - test q).PosSemidef := by
  rcases q with ⟨_ | _, _ | _⟩
  · rw [test,sub_self]
    exact ⟨PosSemidef.one,PosSemidef.zero⟩
  all_goals rw [test]; exact bloch_effect (by norm_num)

theorem response (q i : Pair) :
    2 * (state i * test q).trace.re - 1 =
      if q = (false,false) then 1 else walsh q i * amplitude := by
  rcases q with ⟨_ | _, _ | _⟩
  · rw [test,Matrix.mul_one,(state_valid i).2,Complex.one_re]
    norm_num
  all_goals rw [test,state,bloch_response]; simp [walsh,chip]

theorem signed_response (q i : Pair) :
    walsh q i * (2 * (state i * test q).trace.re - 1) =
      if q = (false,false) then 1 else amplitude := by
  rw [response]
  split
  · rename_i h
    simp [h,walsh,chip]
  rw [←mul_assoc,←sq,walsh_sq,one_mul]

theorem total_response :
    (1 + Real.sqrt 3)/4 * Fintype.card Pair * Fintype.card Pair =
      ∑ q, ∑ i, walsh q i * (2 * (state i * test q).trace.re - 1) := by
  simp only [signed_response,sum_const,card_univ,nsmul_eq_mul]
  norm_num [Pair,Fintype.sum_prod_type,Fintype.sum_bool,amplitude]
  ring

/-- A single qubit attains the prescribed mean signed response exactly. -/
theorem qubit_cost : 2 ∈ costs walsh ((1 + Real.sqrt 3)/4) := by
  exact ⟨Unit,inferInstance,fun _ => (),fun _ => Bool,fun _ => inferInstance,
    fun _ => inferInstance,state,fun q _ => test q,state_valid,fun q _ => test_valid q,
    total_response.le,by simp⟩

end

section

/-- The first parameter gives the probability of sending the true bit.
The second gives the signed mean response after seeing a query and bit. -/
def score (p : Pair → ℝ) (s : Pair → Bool → ℝ) : ℝ :=
  ∑ q, ∑ i, walsh q i * (p i * s q true + (1-p i) * s q false)

def coefficient (p : Pair → ℝ) (q : Pair) := ∑ i, walsh q i * p i

private lemma abs_pair (x y : ℝ) : |x|+|y| = |x+y| ∨ |x|+|y| = |x-y| := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · left
    rw [abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg (add_nonneg hx hy)]
  · right
    rw [abs_of_nonneg hx,abs_of_nonpos hy,abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    ring
  · right
    rw [abs_of_nonpos hx,abs_of_nonneg hy,abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    ring
  · left
    rw [abs_of_nonpos hx,abs_of_nonpos hy,abs_of_nonpos (add_nonpos hx hy)]
    ring

theorem spectral_witness (p : Pair → ℝ) :
    ∃ i, |coefficient p (true,false)| + |coefficient p (false,true)| +
      |coefficient p (true,true)| = |4*p i - ∑ j, p j| := by
  let A := coefficient p (true,false)
  let B := coefficient p (false,true)
  let C := coefficient p (true,true)
  rcases abs_pair A B with h|h
  · rw [h]
    rcases abs_pair (A+B) C with k|k
    · refine ⟨(false,false),?_⟩
      rw [k]
      congr 1
      norm_num [A,B,C,coefficient,walsh,chip,Fintype.sum_prod_type,Fintype.sum_bool]
      ring
    · refine ⟨(true,true),?_⟩
      rw [k,← abs_neg (A+B-C)]
      congr 1
      norm_num [A,B,C,coefficient,walsh,chip,Fintype.sum_prod_type,Fintype.sum_bool]
      ring
  rw [h]
  rcases abs_pair (A-B) C with k|k
  · refine ⟨(true,false),?_⟩
    rw [k,← abs_neg (A-B+C)]
    congr 1
    norm_num [A,B,C,coefficient,walsh,chip,Fintype.sum_prod_type,Fintype.sum_bool]
    ring
  refine ⟨(false,true),?_⟩
  rw [k]
  congr 1
  norm_num [A,B,C,coefficient,walsh,chip,Fintype.sum_prod_type,Fintype.sum_bool]
  ring

private def row_score (p : Pair → ℝ) (s : Pair → Bool → ℝ) (q : Pair) : ℝ :=
  ∑ i, walsh q i * (p i * s q true + (1-p i) * s q false)

private lemma constant_bound (p : Pair → ℝ) (s : Pair → Bool → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hs : ∀ q a, |s q a| ≤ 1) :
    row_score p s (false,false) ≤ 4 := by
  calc
    _ ≤ ∑ _ : Pair, (1 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      have hh (a : Bool) := (abs_le.mp (hs (false,false) a)).2
      rw [show walsh (false,false) i = 1 by simp [walsh,chip],one_mul]
      have ht := mul_le_mul_of_nonneg_left (hh true) (hp i).1
      have hf := mul_le_mul_of_nonneg_left (hh false) (sub_nonneg.mpr (hp i).2)
      linarith only [ht,hf]
    _ = 4 := by norm_num [Pair,Fintype.card_prod]

private lemma row_identity (p : Pair → ℝ) (s : Pair → Bool → ℝ)
    (q : Pair) (hq : q ≠ (false,false)) :
    row_score p s q = coefficient p q * (s q true - s q false) := by
  have hz : ∑ i, walsh q i = 0 := by
    obtain ⟨a,b⟩ := q
    cases a <;> cases b
    · exact (hq rfl).elim
    all_goals norm_num [walsh,chip,Fintype.sum_prod_type,Fintype.sum_bool]
  calc
    _ = ∑ i, ((walsh q i * p i) * (s q true - s q false) + walsh q i * s q false) := by
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [sum_add_distrib,← sum_mul,← sum_mul,hz,zero_mul,add_zero,coefficient]

private lemma nonconstant_bound (p : Pair → ℝ) (s : Pair → Bool → ℝ)
    (hs : ∀ q a, |s q a| ≤ 1) (q : Pair) (hq : q ≠ (false,false)) :
    row_score p s q ≤ 2 * |coefficient p q| := by
  have hd : |s q true - s q false| ≤ 2 :=
    (abs_sub _ _).trans (by linarith only [hs q true,hs q false])
  rw [row_identity p s q hq]
  apply (le_abs_self _).trans
  rw [abs_mul,mul_comm 2]
  exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)

/-- Any fixed decoder is bounded by the best deterministic decoder
for the same possibly randomized encoder. -/
theorem score_le_spectrum (p : Pair → ℝ) (s : Pair → Bool → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hs : ∀ q a, |s q a| ≤ 1) :
    score p s ≤ 4 + 2 * (|coefficient p (true,false)| + |coefficient p (false,true)| +
      |coefficient p (true,true)|) := by
  change ∑ q, row_score p s q ≤ _
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  linarith only [constant_bound p s hp hs,
    nonconstant_bound p s hs (true,false) (by decide),
    nonconstant_bound p s hs (false,true) (by decide),
    nonconstant_bound p s hs (true,true) (by decide)]

/-- The probability that the transmitted bit is a. -/
def signal (p : Pair → ℝ) (a : Bool) (i : Pair) : ℝ := if a then p i else 1-p i

/-- The error relative to signaling a on i alone, counting the
distinguished input once for each nonconstant query. -/
def defect (p : Pair → ℝ) (i : Pair) (a : Bool) : ℝ :=
  3*(1-signal p a i) + ∑ j ∈ univ.erase i, signal p a j

lemma signal_bounds {p : Pair → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (a : Bool) (i : Pair) : 0 ≤ signal p a i ∧ signal p a i ≤ 1 := by
  cases a
  · exact ⟨sub_nonneg.mpr (hp i).2,sub_le_self _ (hp i).1⟩
  exact hp i

lemma defect_nonneg {p : Pair → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (i : Pair) (a : Bool) : 0 ≤ defect p i a :=
  add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (signal_bounds hp a i).2))
    (sum_nonneg fun j _ => (signal_bounds hp a j).1)

lemma defect_eq (p : Pair → ℝ) (i : Pair) (a : Bool) :
    defect p i a = 3 - (4 * signal p a i - ∑ j, signal p a j) := by
  rw [defect,← add_sum_erase univ (signal p a) (mem_univ i)]
  ring

/-- If the total signed correlation is at least 10 minus ε, some
one-versus-three encoder differs from p by weighted error at most ε/2. -/
theorem classical_stability (p : Pair → ℝ) (s : Pair → Bool → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hs : ∀ q a, |s q a| ≤ 1) :
    ∃ i a, score p s + 2*defect p i a ≤ 10 := by
  have h := score_le_spectrum p s hp hs
  obtain ⟨i,hi⟩ := spectral_witness p
  rw [hi] at h
  rcases le_total 0 (4*p i - ∑ j, p j) with he|he
  · refine ⟨i,true,?_⟩
    rw [abs_of_nonneg he] at h
    rw [defect_eq]
    simp only [signal,ite_true]
    linarith only [h]
  refine ⟨i,false,?_⟩
  rw [abs_of_nonpos he] at h
  have hc : ∑ _ : Pair, (1:ℝ) = 4 := by norm_num [Pair,Fintype.card_prod]
  rw [defect_eq]
  simp only [signal,Bool.false_eq_true,ite_false,sum_sub_distrib,hc]
  linarith only [h]

theorem classical_max (p : Pair → ℝ) (s : Pair → Bool → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hs : ∀ q a, |s q a| ≤ 1) :
    score p s ≤ 10 := by
  obtain ⟨i,a,h⟩ := classical_stability p s hp hs
  linarith only [h,defect_nonneg hp i a]

theorem classical_attained :
    ∃ (p : Pair → ℝ) (s : Pair → Bool → ℝ),
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ (∀ q a, |s q a| ≤ 1) ∧ score p s = 10 := by
  let p (i : Pair) : ℝ := if i = (false,false) then 1 else 0
  let s (q : Pair) (a : Bool) : ℝ := if q = (false,false) ∨ a = true then 1 else -1
  refine ⟨p,s,?_,?_,?_⟩
  · intro i
    unfold p
    split <;> norm_num
  · intro q a
    unfold s
    split <;> norm_num
  norm_num [p,s,score,walsh,chip,Fintype.sum_prod_type,Fintype.sum_bool]

/-- At equality the transmitted bit must identify one input against
the other three. In particular randomness in the encoder gives no
further optimal strategies. -/
theorem classical_rigid (p : Pair → ℝ) (s : Pair → Bool → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hs : ∀ q a, |s q a| ≤ 1) (h : score p s = 10) :
    ∃ i a, ∀ j, signal p a j = if j=i then 1 else 0 := by
  obtain ⟨i,a,ha⟩ := classical_stability p s hp hs
  unfold defect at ha
  have hu := (signal_bounds hp a i).2
  have hn (j : Pair) (_ : j ∈ univ.erase i) := (signal_bounds hp a j).1
  have h₀ := sum_nonneg hn
  refine ⟨i,a,fun j => ?_⟩
  by_cases he : j=i
  · subst j
    rw [ite_eq_left rfl]
    linarith only [h,ha,h₀,hu]
  rw [ite_eq_right he]
  have hj := single_le_sum hn (mem_erase.mpr ⟨he,mem_univ j⟩)
  exact le_antisymm (by linarith only [h,ha,hu,hj]) (signal_bounds hp a j).1

/-- Average correctness under independent uniform queries and inputs.
A signed response with mean m agrees with target t in {−1,1} with
probability (1+t*m)/2. -/
def classical_success (p : Pair → ℝ) (s : Pair → Bool → ℝ) : ℝ :=
  (∑ q, ∑ i, (1 + walsh q i * (p i * s q true + (1-p i) * s q false)) / 2) / 16

theorem classical_success_eq (p : Pair → ℝ) (s : Pair → Bool → ℝ) :
    classical_success p s = (16 + score p s) / 32 := by
  have hc : ∑ _ : Pair, ∑ _ : Pair, (1:ℝ) = 16 := by norm_num [Pair,Fintype.card_prod]
  rw [classical_success,score]
  simp only [← sum_div,sum_add_distrib,hc]
  ring

theorem classical_optimal :
    IsGreatest {r : ℝ | ∃ (p : Pair → ℝ) (s : Pair → Bool → ℝ),
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ (∀ q a, |s q a| ≤ 1) ∧ classical_success p s = r}
      (13/16) := by
  constructor
  · obtain ⟨p,s,hp,hs,he⟩ := classical_attained
    exact ⟨p,s,hp,hs,by rw [classical_success_eq,he];norm_num⟩
  rintro _ ⟨p,s,hp,hs,rfl⟩
  rw [classical_success_eq]
  linarith only [classical_max p s hp hs]

end

/-- The same finite experiment has a stability inequality. A score deficit
bounds the loss of purity, the error on the trivial question, and the
deviations of the other three row sums from their common optimum. -/
theorem quantum_stability {K : Type*} [Fintype K] (label : Pair → K)
    (D : K → Type*) [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)]
    (ρ : ∀ i, Matrix (D (label i)) (D (label i)) ℂ)
    (P : Pair → ∀ k, Matrix (D k) (D k) ℂ)
    (hρ : ∀ i, (ρ i).PosSemidef ∧ (ρ i).trace = 1)
    (hP : ∀ j k, (P j k).PosSemidef ∧ (1 - P j k).PosSemidef)
    (hd : (∑ k, Fintype.card (D k) : ℕ) ≤ 2) :
    let R := fun j => ∑ i, walsh j i * (2 * (ρ i * P j (label i)).trace.re - 1)
    let w : ℝ := 4 * amplitude
    let e : Pair := (false,false)
    8*(4-∑ i, (ρ i * ρ i).trace.re) +
      (∑ j ∈ univ.erase e, (R j-w)^2) + 2*w*(4-R e)
      ≤ 2*w*(4*(1+Real.sqrt 3) - ∑ j, R j) := by
  intro R w e
  let Q (j : Pair) (k : K) : Matrix (D k) (D k) ℂ := if j = e then 1 else P j k
  have hQ (j : Pair) (k : K) : (Q j k).PosSemidef ∧ (1 - Q j k).PosSemidef := by
    unfold Q
    split
    · exact always_yes (D k)
    · exact hP j k
  have htime := memory_second_purity (z:=walsh) (fun i i' => by
    by_cases he : i = i' <;> simpa [he] using walsh_orthogonal i i') label D ρ Q hρ hQ
      (fun _ => 1)
  have hpur (i : Pair) : 0 ≤ (ρ i * ρ i).trace.re := by
    have he : ‖vec (ρ i)‖^2 = (ρ i * ρ i).trace.re := by
      rw [vec_norm_sq, (hρ i).1.isHermitian.eq]
    exact he ▸ sq_nonneg ‖vec (ρ i)‖
  let S := ∑ i, (ρ i * ρ i).trace.re
  have hs : 0 ≤ S := sum_nonneg fun i _ => hpur i
  have hc : (Fintype.card Pair : ℝ) = 4 := by norm_num [Pair,Fintype.card_prod]
  simp only [one_mul, one_pow, hc] at htime
  have ht := htime.trans (mul_le_mul_of_nonneg_left
    (show ((∑ k, Fintype.card (D k) : ℕ) : ℝ) ≤ 2 by exact_mod_cast hd)
    (show 0 ≤ 4 * S by positivity))
  let L := (univ : Finset Pair).erase e
  have he : (∑ i, walsh e i * (2 * (ρ i * Q e (label i)).trace.re - 1)) = 4 := by
    have h (i : Pair) : walsh e i * (2 * (ρ i * Q e (label i)).trace.re - 1) = 1 := by
      simp only [Q,ite_eq_left rfl,Matrix.mul_one,(hρ i).2,Complex.one_re]
      rw [show walsh e i = 1 from constant_row i]
      norm_num
    simp only [h,sum_const,card_univ,nsmul_eq_mul,hc,mul_one]
  rw [← add_sum_erase _ _ (mem_univ e),he] at ht
  have h₂ : 4^2 + ∑ j ∈ L, (R j)^2 ≤ 4*S*2 := by
    refine le_trans (le_of_eq (congrArg (fun y : ℝ => 4^2+y) ?_)) ht
    apply sum_congr rfl
    intro j hj
    simp only [Q, R, ite_eq_right (mem_erase.mp hj).1]
  have hl : (L.card : ℝ) = 3 := by
    norm_num [L,card_erase_of_mem (mem_univ e),Pair,Fintype.card_prod]
  have hv : (∑ j ∈ L, (R j-w)^2) = (∑ j ∈ L, R j^2) -
      2*w*(∑ j ∈ L, R j) + 3*w^2 := by
    rw [← hl,← nsmul_eq_mul,← sum_const,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hw : 3*w^2 = 16 := by
    unfold w
    rw [mul_pow,amplitude_sq]
    norm_num
  have hr : w * Real.sqrt 3 = 4 := by
    unfold w amplitude
    linear_combination (4/3 : ℝ) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [← add_sum_erase _ R (mem_univ e)]
  change 8*(4-S) + (∑ j ∈ L, (R j-w)^2) + 2*w*(4-R e)
      ≤ 2*w*(4*(1+Real.sqrt 3) - (R e + ∑ j ∈ L, R j))
  linarith only [h₂,hv,hw,hr]

/-- Equality forces pure states on all four inputs and fixes every row
score, even if the encoder originally used mixed states or split labels. -/
theorem quantum_rigid {K : Type*} [Fintype K] (label : Pair → K)
    (D : K → Type*) [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)]
    (ρ : ∀ i, Matrix (D (label i)) (D (label i)) ℂ)
    (P : Pair → ∀ k, Matrix (D k) (D k) ℂ)
    (hρ : ∀ i, (ρ i).PosSemidef ∧ (ρ i).trace = 1)
    (hP : ∀ j k, (P j k).PosSemidef ∧ (1 - P j k).PosSemidef)
    (hd : (∑ k, Fintype.card (D k) : ℕ) ≤ 2)
    (h : 4*(1+Real.sqrt 3) ≤
      ∑ j, ∑ i, walsh j i * (2 * (ρ i * P j (label i)).trace.re - 1)) :
    (∀ i, (ρ i * ρ i).trace.re = 1) ∧
      ∀ j, (∑ i, walsh j i * (2 * (ρ i * P j (label i)).trace.re - 1)) =
        if j = (false,false) then 4 else 4 * amplitude := by
  let R := fun j => ∑ i, walsh j i * (2 * (ρ i * P j (label i)).trace.re - 1)
  let e : Pair := (false,false)
  let w := 4 * amplitude
  have hw : 0 < w := by unfold w amplitude; positivity
  have hc : ∑ _i : Pair, (1:ℝ) = 4 := by norm_num [Pair,Fintype.card_prod]
  have hpi (i : Pair) (_ : i ∈ univ) : 0 ≤ 1 - (ρ i * ρ i).trace.re := by
    have hh := state_norm (hρ i).1 (hρ i).2
    rw [vec_norm_sq,(hρ i).1.isHermitian.eq] at hh
    exact sub_nonneg.mpr hh
  have ht := sum_nonneg hpi
  rw [sum_sub_distrib,hc] at ht
  have hv (j : Pair) (_ : j ∈ univ.erase e) := sq_nonneg (R j-w)
  have hz := sum_nonneg hv
  have he : R e ≤ 4 := by
    rw [← hc]
    apply sum_le_sum
    intro i _
    rw [show walsh e i = 1 from constant_row i,one_mul]
    exact (abs_le.mp (response_interval (hρ i).1 (hρ i).2
      (hP e (label i)).1 (hP e (label i)).2)).2
  have hr := quantum_stability label D ρ P hρ hP hd
  have hi := hr.trans (mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2*w by positivity) (sub_nonpos.mpr h))
  have hp : 0 ≤ 2*w*(4-R e) := mul_nonneg (by positivity) (sub_nonneg.mpr he)
  constructor
  · intro i
    have hu := single_le_sum hpi (mem_univ i)
    rw [sum_sub_distrib,hc] at hu
    linarith only [hu,hpi i (mem_univ i),hi,hz,hp]
  intro j
  by_cases hj : j = e
  · subst j
    rw [ite_eq_left rfl]
    change R e = 4
    have hn : 2*w*(4-R e) = 0 := by linarith only [ht,hz,hi,hp]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left (by positivity))).symm
  rw [ite_eq_right hj]
  have hu := single_le_sum hv (mem_erase.mpr ⟨hj,mem_univ j⟩)
  have hs : (R j-w)^2 = 0 := by linarith only [sq_nonneg (R j-w),hu,hi,ht,hp]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)

/-- Dimension two permits a single qubit or classically labelled branches
whose dimensions sum to two. The optimum applies to the entire class. -/
theorem quantum_optimal :
    IsGreatest {p : ℝ | ∃ (b : ℝ) (n : ℕ), n ≤ 2 ∧ n ∈ costs walsh b ∧ p = (1+b)/2}
      ((5+Real.sqrt 3)/8) := by
  constructor
  · exact ⟨_,2,le_rfl,qubit_cost,by ring⟩
  rintro _ ⟨b,n,hc,hn,rfl⟩
  linarith only [dimension_two_upper hc hn]

theorem strict_advantage : (13/16 : ℝ) < (5+Real.sqrt 3)/8 := by
  have : (3/2:ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith only [this]

end TwoBits

end QGCT.NameGrowth
