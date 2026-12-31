module

public import QGCT.Entropy.LogPrice

/-!
# Simulating a fixed finite experiment

One common background and one bundle per reading work on the whole
power set. The threshold is allowed to depend on the experiment.
The linear dependence on input length holds uniformly over prices.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Finset
open Real (logb)

namespace QGCT.Entropy

variable {n b : ℕ} {I : Type*}

/-- A rescaled, conditioned profile of unions. The scale can be forced
above a prescribed lower bound. -/
def Simulates (p : SubmodPrice n b) (h : Set I → ℝ) (ε : ℝ) (D : ℕ) : Prop :=
  ∃ (T : Pool n) (A : I → Pool n) (q : ℕ), D < q ∧
    ∀ s : Set I, |(p.gain T (collect A s) : ℝ) / q - h s| < ε

theorem rescale_error {a r t : ℕ} (ht : 0 < t) {h y ε : ℝ}
    (ha : |(a : ℝ) / r - y| ≤ 4) (hy : |y / t - h| < ε / 2) (he : 4 / (t : ℝ) < ε / 2) :
    |(a : ℝ) / ↑(r*t) - h| < ε := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  rw [Nat.cast_mul, div_mul_eq_div_div]
  have hh : |(a : ℝ) / r / t - y / t| < ε / 2 := by
    rw [← sub_div, abs_div, abs_of_pos ht']
    exact (div_le_div_of_nonneg_right ha ht'.le).trans_lt he
  rw [← Real.dist_eq]
  exact (dist_triangle _ (y / t) _).trans_lt (by
    rw [Real.dist_eq, Real.dist_eq]
    exact (add_lt_add hh hy).trans_eq (add_halves _))

theorem threshold {n b D B d : ℕ} :
    (d*d+1) * (b + n * (B*b + D + 4*b)) ≤
      (d*d+1) * (B+5) * (n+1) * (b+D) := by
  rw [Nat.mul_assoc _ (n+1), Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (B+5)*(b+D) + n*((B+5)*(b+D)) := by
      apply Nat.add_le_add
      · nlinarith only [Nat.zero_le (B*b), Nat.zero_le (B*D), Nat.zero_le b, Nat.zero_le D]
      · apply Nat.mul_le_mul_left
        nlinarith only [Nat.zero_le (B*D), Nat.zero_le b, Nat.zero_le D]
    _ = _ := by ring

variable {Ω : Type*} {β : I → Type*} {γ : Set I → Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype I] [∀ i, Fintype (β i)] [∀ s, DecidableEq (γ s)]

/-- An abstract finite experiment, with possibly different alphabets
for the joint readings and the tuples they encode. -/
theorem experiment (X : (i : I) → Ω → β i) (Y : (s : Set I) → Ω → γ s)
    (hr : ∀ s, Reads X s (Y s)) (hb : ∀ s, Balanced (Y s))
    (h : Set I → ℝ) {ε : ℝ} (t : ℕ) (ht : 0 < t) (he : 4 / (t : ℝ) < ε / 2)
    (ha : ∀ s, |logb 2 (Fintype.card (Set.range (Y s))) / t - h s| < ε / 2) :
    ∃ K : ℕ, ∀ {n b D : ℕ} (p : SubmodPrice n b) (f : BooleanFunction n),
      K * (n+1) * (b+D) < p.value {f} → Simulates p h ε D := by
  let B := univ.sup (fun s => decoderBound β s (Y s))
  let d := Nat.log 2 (Fintype.card Ω)
  refine ⟨(d*d+1)*(B+5), ?_⟩
  intro n b D p f hf
  obtain ⟨C,hC⟩ := find_cube p d (B*b + D) f (threshold.trans_lt hf)
  refine ⟨C.background, observations X (sample Ω ∘ C.read), C.scale*t,
    lt_of_lt_of_le (by omega : D < C.scale) (Nat.le_mul_of_pos_right _ ht), ?_⟩
  intro s
  have hB : decoderBound β s (Y s) ≤ B :=
    le_sup (f := fun s => decoderBound β s (Y s)) (mem_univ s)
  have hc : decoderBound β s (Y s) * b < C.scale :=
    (Nat.mul_le_mul_right _ hB).trans_lt ((Nat.le_add_right _ _).trans_lt hC)
  exact rescale_error ht ((hr s).approx (hb s) C hc) (ha s) he

end QGCT.Entropy
