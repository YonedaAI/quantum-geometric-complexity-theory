module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Sums of a strictly increasing sequence approaching one

Isolation, including at absent values, is relative to the specified
number of terms. An isolated frequency can be extended by any
sufficiently high rung without losing isolation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

structure Ladder (g : ℕ → ℝ) : Prop where
  mono : StrictMono g
  lo : ∀ k, 0 ≤ g k
  hi : ∀ k, g k < 1
  limit : Tendsto g atTop (𝓝 1)

/-- Modes may be interleaved across several channels. -/
structure Approach (g : ℕ → ℝ) : Prop where
  inj : Function.Injective g
  hi : ∀ k, g k < 1
  limit : Tendsto g atTop (𝓝 1)

theorem Ladder.approach {g : ℕ → ℝ} (h : Ladder g) : Approach g :=
  ⟨h.mono.injective,h.hi,h.limit⟩

def total (g : ℕ → ℝ) (l : List ℕ) := (l.map g).sum

def Rep (g : ℕ → ℝ) (d : ℕ) (t : ℝ) := ∃ l : List ℕ, l.length = d ∧ total g l = t

def Isolated (g : ℕ → ℝ) (d : ℕ) (t : ℝ) :=
  ∀ᶠ s in 𝓝 t, Rep g d s → s = t

def Good (g : ℕ → ℝ) (d : ℕ) (t : ℝ) :=
  Isolated g d t ∧ (d:ℝ) < t+1

def Once (g : ℕ → ℝ) (d : ℕ) (t : ℝ) (k : ℕ) :=
  ∀ l : List ℕ, l.length = d → total g l = t → l.count k = 1

variable {g : ℕ → ℝ} {d k : ℕ} {t : ℝ}

@[simp] theorem total_nil (g : ℕ → ℝ) : total g [] = 0 := rfl
@[simp] theorem total_cons (g : ℕ → ℝ) (i : ℕ) (l : List ℕ) :
    total g (i::l) = g i + total g l := rfl

theorem total_append (g : ℕ → ℝ) (l r : List ℕ) :
    total g (l++r) = total g l + total g r := by simp [total]

theorem good_zero (g : ℕ → ℝ) : Good g 0 0 := by
  refine ⟨Eventually.of_forall ?_,by norm_num⟩
  rintro _ ⟨l,hl,rfl⟩
  simp [List.length_eq_zero_iff.mp hl]

theorem Ladder.bound (h : Ladder g) (l : List ℕ) : total g l ≤ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [total_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [(h.hi i)]

theorem limited (g : ℕ → ℝ) (N d : ℕ) :
    {t | ∃ l : List ℕ, l.length = d ∧ total g l = t ∧ ∀ i ∈ l, i < N}.Finite := by
  induction d with
  | zero =>
    apply (Set.finite_singleton (0:ℝ)).subset
    rintro _ ⟨l,h,rfl,_⟩
    simp [List.length_eq_zero_iff.mp h]
  | succ d ih =>
    apply ((Set.finite_Iio N).biUnion (fun i _ => ih.image (fun t => g i + t))).subset
    rintro _ ⟨l,h,rfl,hl⟩
    cases l with
    | nil => simp at h
    | cons i l =>
      apply Set.mem_biUnion (hl i List.mem_cons_self)
      exact ⟨_,⟨l,Nat.succ.inj h,rfl,fun _ hx => hl _ (List.mem_cons_of_mem _ hx)⟩,rfl⟩

theorem Approach.single (h : Approach g) (t : ℝ) (k : ℕ) :
    ∀ᶠ u in 𝓝 (t+g k), ∀ j, u = t+g j → j = k := by
  obtain ⟨c,hc,hc'⟩ := exists_between (h.hi k)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.limit.eventually_const_lt hc')
  have hn : ∀ᶠ u in 𝓝 (t+g k), ∀ j ∈ Set.Iio N, u = t+g j → j = k := by
    apply (eventually_all_finite (Set.finite_Iio N)).mpr
    intro j _
    by_cases he : j = k
    · exact Eventually.of_forall fun _ _ => he
    have hh : t+g k ≠ t+g j := fun eq => he (h.inj (add_left_cancel eq.symm))
    filter_upwards [tendsto_id.eventually_ne hh] with u hu
    exact fun e => (hu e).elim
  filter_upwards [hn,gt_mem_nhds (add_lt_add_right hc t)] with u hu hu' j he
  rcases lt_or_ge j N with hj|hj
  · exact hu j hj he
  rw [he] at hu'
  exact ((add_lt_add_right (hN _ hj) t).not_ge hu'.le).elim

end QGCT.Jets
