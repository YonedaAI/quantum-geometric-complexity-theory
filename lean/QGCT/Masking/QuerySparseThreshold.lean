module

public import QGCT.Masking.QuerySparseNecessary
public import QGCT.Masking.QueryFreeCriterion

/-!
# Sharp threshold for geometrically many initial coordinates

At support Θ(aⁿ), error b⁻ⁿ and a sublinear query budget, cost
preservation holds precisely when the order reaches Ω(n/log n),
b ≥ 2 and a b² ≥ 2^(c+1). All equalities are included.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Sparsify

variable {L T K R S Q : ℕ → ℕ} {e : ℕ → ℝ} {d r c l : ℕ}
    {f g : Tables} {a b w : ℝ} {M : Magnitude.Tests}

def Sublinear (T : ℕ → ℕ) :=
  (fun n => (T n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ))

theorem Sublinear.poly (h : Sublinear T) : PolynomiallyBounded T :=
  (show PolynomiallyBounded (fun n : ℕ => n) by fun_prop).mono
    (by filter_upwards [Mixed.sublinear h 1] with n hn; simpa only [one_mul] using hn)

theorem Sublinear.room (h : Sublinear T) (ha : 1 < a) :
    ∀ᶠ n in atTop, (2:ℝ)^(4*T n) ≤ a^n := by
  apply Mixed.subexp _ ha
  intro j
  filter_upwards [Mixed.sublinear h (j*4)] with n hn
  simpa only [mul_assoc] using hn

theorem Keeps.rate (h : Keeps l T Q (fun n => 1/b^n)) (ht : Sublinear T)
    (hb : 0 < b) (ha : 0 < a) (he : a < 2^(l+2)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n in atTop, C*a^n < (2:ℝ)^(Q n) * (b^2)^n := by
  obtain ⟨p,hp,hp'⟩ := h.necessary (Eventually.of_forall fun n => by positivity) ht.poly
  let u := Real.sqrt (2^(l+2)/a)
  have hu : 1 < u := (Real.lt_sqrt (by norm_num)).mpr (by
    rw [one_pow,one_lt_div ha]
    exact he)
  have hv : a*u^2 = 2^(l+2) := by
    unfold u
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ ha.ne']
  have hq : PolynomiallyBounded (fun n => ⌈C⌉₊ * p n) := by fun_prop
  filter_upwards [hp',Noise.growth_geometric hq hu,ht.room hu] with n hn hc hr
  rw [Nat.cast_mul] at hc
  have hh := (mul_le_mul_of_nonneg_right (Nat.le_ceil C)
    (by positivity : 0 ≤ (p n:ℝ))).trans hc
  rw [one_div,inv_pow,inv_mul_eq_div,div_lt_iff₀ (by positivity),pow_add (2:ℝ) (Q n),
    ← pow_mul (2:ℝ),mul_comm n,pow_mul (2:ℝ) (l+2),← pow_mul b,mul_comm n,pow_mul b,← hv,mul_pow] at hn
  have hm : 0 < u := zero_lt_one.trans hu
  have hl : (2:ℝ)^(4*T n) * (C*p n) ≤ (u^2)^n := by
    rw [← pow_mul,mul_comm 2 n,pow_mul u,sq]
    exact mul_le_mul hr hh (by positivity) (by positivity)
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (u^2)^n)
  calc
    _ = C * (a^n*(u^2)^n) := by ring
    _ < C * (2^(Q n)*2^(4*T n)*p n*(b^2)^n) := mul_lt_mul_of_pos_left hn hC
    _ = 2^(Q n)*(b^2)^n * (2^(4*T n)*(C*p n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

def Effective (l : ℕ) (T : ℕ → ℕ) (a b : ℝ) :=
  (fun n : ℕ => (n:ℝ)/Real.log n) =O[atTop] (fun n => (T n:ℝ)) ∧
    2 ≤ b ∧ 2^(l+2) ≤ a*b^2

theorem Keeps.effective (h : Keeps l T Q (fun n => 1/b^n)) (ht : Sublinear T)
    (hq : Geometric Q a) (ha : 1 ≤ a) (hb : 0 < b) : Effective l T a b := by
  obtain ⟨_,hs,hb'⟩ := h.free.necessary hb (by fun_prop) ht.poly
  refine ⟨hs,hb',?_⟩
  by_contra! hh
  obtain ⟨C,hC,hq⟩ := hq
  obtain ⟨n,hn,hp⟩ := (hq.and (h.rate ht hb (by positivity) hh (zero_lt_one.trans_le hC))).exists
  rw [mul_pow,← mul_assoc] at hp
  exact hp.not_ge (mul_le_mul_of_nonneg_right hn.2 (by positivity))

theorem classify (ht : Sublinear T) (hq : Geometric Q a) (ha : 1 ≤ a) (hb : 0 < b) :
    let data := Checks (fun _ => l) T Q (fun n => 1/b^n)
    (Magnitude.Preserves data size ↔ Effective l T a b) ∧
      (Magnitude.Preserves data batchSize ↔ Effective l T a b) := by
  have hu (he : Effective l T a b) :
      Cycles.Both (Checks (fun _ => l) T Q (fun n => 1/b^n)) :=
    hq.sufficient ((scale_iff_bigO _).mpr he.1) he.2.1 he.2.2
  exact ⟨⟨fun h => Keeps.effective (.inl h) ht hq ha hb,fun h => (hu h).1⟩,
    ⟨fun h => Keeps.effective (.inr h) ht hq ha hb,fun h => (hu h).2⟩⟩

theorem sharp (hc : 0 < c) (ht : Sublinear T) (ha : 1 ≤ a) (hb : 0 < b) :
    let data := fun n (f g : BooleanFunction n) => Agrees f g c (T n) (bits a n) (1/b^n)
    let ok := (fun n : ℕ => (n:ℝ)/Real.log n) =O[atTop] (fun n => (T n:ℝ)) ∧
      2 ≤ b ∧ 2^(c+1) ≤ a*b^2
    (Magnitude.Preserves data size ↔ ok) ∧ (Magnitude.Preserves data batchSize ↔ ok) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  exact classify (l := l) ht (geometric_bits ha) ha hb

end Coherent.Sparsify

end QGCT.Masking
