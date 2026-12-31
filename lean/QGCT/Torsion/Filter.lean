module

public import QGCT.Spectral.State

/-!
# A linear filter for an ordered spectral grid

The test at level d needs only moments 0 through d. It annihilates
each of the first d grid points and is strictly positive above them.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical
open QGCT.Spectral QGCT.Comparison

namespace QGCT.Torsion

def reject (m : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, t => m t
  | d+1, t => reject m d (t+1) - frequency d * reject m d t

def multiplier (d : ℕ) (x : ℝ) := ∏ i ∈ range d, (x - frequency i)

theorem initial {m n : ℕ → ℝ} {d t : ℕ}
    (h : ∀ j, j ≤ t + d → m j = n j) : reject m d t = reject n d t := by
  induction d generalizing t with
  | zero => exact h _ (by omega)
  | succ d ih =>
    rw [reject,reject,ih (t := t+1) (fun i hi => h i (by omega)),ih (fun i hi => h i (by omega))]

theorem vanishes {k d : ℕ} (h : k < d) : multiplier d (frequency k) = 0 := by
  exact prod_eq_zero (mem_range.mpr h) (sub_self _)

theorem positive {k d : ℕ} (h : d ≤ k) : 0 < multiplier d (frequency k) :=
  prod_pos fun _ hi => sub_pos.mpr (ordered ((mem_range.mp hi).trans_le h))

theorem bounds (k d : ℕ) : multiplier d (frequency k) ∈ Set.Icc (0:ℝ) 1 := by
  rcases lt_or_ge k d with h|h
  · simp [vanishes h]
  refine ⟨(positive h).le,prod_le_one₀ ?_ ?_⟩
  · exact fun i hi => (sub_pos.mpr (ordered ((mem_range.mp hi).trans_le h))).le
  exact fun i _ => (sub_le_self _ (freq_nonneg i)).trans (freq_lt _).le

variable {p a : ℕ → ℝ}

theorem filter_sum (h : Data p a) (d t : ℕ) :
    HasSum (fun j => p j * a j ^ t * multiplier d (a j)) (reject (moment p a) d t) := by
  induction d generalizing t with
  | zero => simpa [multiplier,reject] using h.has t
  | succ d ih =>
    rw [reject]
    refine ((ih (t+1)).sub ((ih t).mul_left (frequency d))).congr_fun fun j => ?_
    simp only [multiplier,prod_range_succ,pow_succ]
    ring

def signal (m : ℕ → ℝ) (d : ℕ) := reject m d 0 / 2

theorem read (h : Data p a) (d : ℕ) :
    HasSum (fun j => p j * multiplier d (a j)) (2 * signal (moment p a) d) := by
  rw [signal,← mul_div_assoc,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simpa using filter_sum h d 0

theorem budget (h : Data p a) (hg : ∀ j, ∃ i, a j = frequency i)
    (hp : HasSum p 1) (d : ℕ) :
    signal (moment p a) d ∈ Set.Icc (0:ℝ) (1/2) := by
  have hl (j) : 0 ≤ p j * multiplier d (a j) := by
    obtain ⟨i,hi⟩ := hg j
    rw [hi]
    exact mul_nonneg (h.pos j) (bounds i d).1
  have hu (j) : p j * multiplier d (a j) ≤ p j := by
    obtain ⟨i,hi⟩ := hg j
    rw [hi]
    exact mul_le_of_le_one_right (h.pos j) (bounds i d).2
  have ht := read h d
  have hn := ht.nonneg hl
  have hm := hasSum_le hu ht hp
  constructor <;> linarith

theorem works (h : Data p a) (hg : ∀ j, ∃ i, a j = frequency i) (d : ℕ) :
    0 < signal (moment p a) d ↔ ∃ j k, 0 < p j ∧ a j = frequency k ∧ d ≤ k := by
  have ht := read h d
  constructor
  · intro hh
    by_contra! he
    have hz : (fun j => p j * multiplier d (a j)) = 0 := by
      funext j
      obtain ⟨k,hk⟩ := hg j
      rcases (h.pos j).eq_or_lt with hp|hp
      · rw [← hp,zero_mul,Pi.zero_apply]
      rw [hk,vanishes (he j k hp hk),mul_zero,Pi.zero_apply]
    rw [hz] at ht
    have := ht.unique hasSum_zero
    linarith
  rintro ⟨j,k,hp,hk,hd⟩
  have hl (i) : 0 ≤ p i * multiplier d (a i) := by
    obtain ⟨r,hr⟩ := hg i
    rw [hr]
    exact mul_nonneg (h.pos i) (bounds r d).1
  have hs := ht.summable.tsum_pos hl j (by rw [hk]; exact mul_pos hp (positive hd))
  rw [ht.tsum_eq] at hs
  linarith

end QGCT.Torsion
