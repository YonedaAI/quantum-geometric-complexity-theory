module

public import QGCT.Jets.Words

/-!
# Extraction of a single frequency from the convolution
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

def spike (t x : ℝ) : ℝ := if x=t then 1 else 0

def atom (p g : ℕ → ℝ) (A : Axis) (w : List ℕ) (t : ℝ) := run p g A w 0 (spike t)
def weightAt (p g : ℕ → ℝ) (A : Axis) (P : Expr) (t : ℝ) := reduce P (fun w => atom p g A w t)

theorem spike_test (t : ℝ) : Test (spike t) := by
  intro x _
  unfold spike
  split <;> simp

variable {p g : ℕ → ℝ} {A : Axis} {t : ℝ} {w : List ℕ}

theorem translate (p g : ℕ → ℝ) (A : Axis) (w : List ℕ) (t x y : ℝ) :
    run p g A w (x + y) (spike t) = run p g A w y (spike (t-x)) := by
  induction w generalizing y with
  | nil => simp [spike,eq_sub_iff_add_eq,add_comm]
  | cons r w ih =>
    rw [run_cons,run_cons]
    exact tsum_congr fun j => by rw [add_assoc,ih]

theorem shifted (p g : ℕ → ℝ) (A : Axis) (w : List ℕ) (t x : ℝ) :
    run p g A w x (spike t) = atom p g A w (t-x) := by
  simpa only [atom,add_zero] using translate p g A w t x 0

theorem Law.atom_sum (h : Law p g) (A : Axis) (r : ℕ) (w : List ℕ) (t : ℝ) :
    HasSum (fun j => A.factor p g r j * atom p g A w (t-A.freq j)) (atom p g A (r::w) t) := by
  have hs := (h.summable A r w (le_refl (0:ℝ)) (spike_test t)).hasSum
  rw [atom,run_cons]
  simpa only [zero_add,shifted] using hs

theorem Law.pref_sum (h : Law p g) (A : Axis) (r : ℕ) (P : Expr) (t : ℝ) :
    HasSum (fun j => A.factor p g r j * weightAt p g A P (t-A.freq j)) (weightAt p g A (pref r P) t) := by
  rw [weightAt,reduce_pref]
  have hh := reduce_has P (f := fun j w => A.factor p g r j * atom p g A w (t-A.freq j))
    (g := fun w => atom p g A (r::w) t) (fun w => h.atom_sum A r w t)
  exact hh.congr_fun fun j => (reduce_mul P _ _).symm

theorem atom_missing (p : ℕ → ℝ) (hn : ¬Rep A.freq w.length t) : atom p g A w t = 0 := by
  induction w generalizing t with
  | nil =>
    exact ite_eq_right (fun hh => hn ⟨[],rfl,hh⟩)
  | cons r w ih =>
    rw [atom,run_cons,← tsum_zero (β := ℕ) (α := ℝ)]
    apply tsum_congr
    intro j
    have ht : ¬Rep A.freq w.length (t-A.freq j) := by
      rintro ⟨l,hl,he⟩
      exact hn ⟨j::l,by simp [hl],by rw [total_cons,he]; ring⟩
    rw [tsum_zero,zero_add,shifted,ih ht,mul_zero]

theorem weight_missing (p : ℕ → ℝ) {P : Expr} (hn : ∀ e ∈ P, ¬Rep A.freq e.2.length t) :
    weightAt p g A P t = 0 :=
  reduce_zero _ (fun e he => atom_missing p (hn e he))

theorem lower_vanish (A : Axis) (g : ℕ → ℝ) {d : ℕ} (ht : A.ok d t) (hw : w.length < d)
    (p : ℕ → ℝ) : atom p g A w t = 0 :=
  atom_missing p (A.lower ht hw)

end QGCT.Jets
