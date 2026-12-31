module

public import QGCT.Uniform.Neighborhood
public import QGCT.Uniform.Approximation

/-!
# Smoothing a color over increasing neighborhoods

The average of k nested binary tests is a rational observation. The
observation is one on the original color, zero on a region far from
it, and changes by at most 1/k along each undirected step.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM Set
open scoped Classical

namespace QGCT.Uniform.Local

variable {I : Type} (p : I → Word → Word) (A : Set Word)

def score : ℕ → Word → ℕ
  | 0, _ => 0
  | k+1,x => score k x + if x ∈ grow p A k then 1 else 0

theorem score_le (k : ℕ) (x : Word) : score p A k x ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [score]
    split <;> omega

theorem score_one (k : ℕ) {x : Word} (hx : x ∈ A) : score p A k x = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [score,ih,contains p k hx]

theorem score_zero (k : ℕ) {x : Word} (hx : x ∉ grow p A k) : score p A k x = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : x ∉ grow p A k := fun h => hx (grows p k h)
    simp [score,ih h,h]

theorem score_decidable [Finite I] (hp : ∀ i, IsComputable (p i) encBits encBits)
    (ha : IsDecidable A encBits) (k : ℕ) (R : ℕ → Prop) :
    IsDecidable {x | R (score p A k x)} encBits := by
  induction k generalizing R with
  | zero =>
    by_cases h : R 0
    · simpa [score,h] using (isDecidable_of_mem_P (enc := encBits)
        Cslib.Complexity.empty_mem_P).compl
    simpa [score,h] using (isDecidable_of_mem_P (enc := encBits) Cslib.Complexity.empty_mem_P)
  | succ k ih =>
    have hd := grow_decidable p hp ha k
    have he : {x | R (score p A (k+1) x)} =
        (grow p A k ∩ {x | R (score p A k x + 1)}) ∪
        ((grow p A k)ᶜ ∩ {x | R (score p A k x)}) := by
      ext x
      by_cases hx : x ∈ grow p A k <;> simp [score,hx]
    rw [he]
    exact (hd.inter (ih (fun t => R (t+1)))).union (hd.compl.inter (ih R))

theorem shift_le (i : I) (k : ℕ) (x : Word) :
    score p A k (p i x) ≤ score p A (k+1) x := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    conv_lhs => rw [score]
    conv_rhs => rw [score]
    refine Nat.add_le_add ih ?_
    by_cases h : p i x ∈ grow p A k
    · have h' : x ∈ grow p A (k+1) := by
        rw [grow]
        exact Or.inr (mem_iUnion.mpr ⟨i,h⟩)
      simp [h,h']
    simp [h]

theorem neighbor (i : I) (k : ℕ) (x : Word) :
    score p A k (p i x) ≤ score p A k x + 1 := by
  apply (shift_le p A i k x).trans
  rw [score]
  split <;> omega

variable {k : ℕ}

def ramp (hk : 0 < k) : Reading where
  value x := score p A k x / (k:ℝ)
  lo _ := by positivity
  hi x := (div_le_one (by positivity)).mpr (by exact_mod_cast score_le p A k x)

theorem ramp_effective [Finite I] (hp : ∀ i, IsComputable (p i) encBits encBits)
    (ha : IsDecidable A encBits) (hk : 0 < k) : (ramp p A hk).EffectiveCuts :=
  fun q => score_decidable p A hp ha k (fun s => (q:ℝ) < s / (k:ℝ))

theorem ramp_high (hk : 0 < k) {x : Word} (hx : x ∈ A) : (ramp p A hk).value x = 1 := by
  exact (congrArg (fun t : ℕ => t / (k:ℝ)) (score_one p A k hx)).trans
    (div_self (by positivity))

theorem ramp_low (hk : 0 < k) {x : Word} (hx : x ∉ grow p A k) :
    (ramp p A hk).value x = 0 := by simp [ramp,score_zero p A k hx]

theorem ramp_step (i : I) (hp : Function.Involutive (p i)) (hk : 0 < k) (x : Word) :
    |(ramp p A hk).value (p i x) - (ramp p A hk).value x| ≤ 1/(k:ℝ) := by
  have h₁ := neighbor p A i k x
  have h₂ := neighbor p A i k (p i x)
  rw [hp] at h₂
  simp only [ramp,← sub_div, abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (by exact_mod_cast h₁),
    sub_le_iff_le_add'.mpr (by exact_mod_cast h₂)⟩

end QGCT.Uniform.Local
