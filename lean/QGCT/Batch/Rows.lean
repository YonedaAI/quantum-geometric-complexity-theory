module

public import QGCT.Batch.Exchange
public import Mathlib.Data.Multiset.Count

/-!
# Elimination rows with operational certificates

A row consists of a multiset inequality and a natural number of copies
of the objective constraint. The only operations needed for elimination
are addition and multiplication by a natural number. Consequently every
row produced by elimination retains a concrete sequential execution.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical

variable {α : Type*}

/-- A row asserts that the output load plus `tests` copies of the target
score are at most the input load plus `cost`. -/
structure Row (α : Type*) where
  take : Multiset α
  give : Multiset α
  cost : ℕ
  tests : ℕ

namespace Row

def base (m : Move α) : Row α := ⟨m.take, m.give, m.cost, 0⟩

def objective (s t : α) : Row α := ⟨{t}, {s}, 0, 1⟩

def plus (l r : Row α) : Row α :=
  ⟨l.take + r.take, l.give + r.give, l.cost + r.cost, l.tests + r.tests⟩

def scale (k : ℕ) (l : Row α) : Row α :=
  ⟨k • l.take, k • l.give, k * l.cost, k * l.tests⟩

def eval (l : Row α) (p : α → ℚ) (r : ℚ) : ℚ :=
  load p l.give + l.tests * r - (load p l.take + l.cost)

theorem eval_plus (l m : Row α) (p : α → ℚ) (r : ℚ) :
    (l.plus m).eval p r = l.eval p r + m.eval p r := by
  simp only [eval, plus, load_add, Nat.cast_add]
  ring

theorem eval_scale (k : ℕ) (l : Row α) (p : α → ℚ) (r : ℚ) :
    (l.scale k).eval p r = k * l.eval p r := by
  simp only [eval, scale, load_smul, Nat.cast_mul]
  ring

section Coefficients

variable [DecidableEq α]

def coeff (l : Row α) (x : α) : ℚ := (l.give.count x : ℚ) - l.take.count x

def pos (l : Row α) (x : α) := l.give.count x - l.take.count x

def neg (l : Row α) (x : α) := l.take.count x - l.give.count x

theorem coeff_plus (l m : Row α) (x : α) : (l.plus m).coeff x = l.coeff x + m.coeff x := by
  simp only [coeff, plus, Multiset.count_add, Nat.cast_add]
  ring

theorem coeff_scale (k : ℕ) (l : Row α) (x : α) : (l.scale k).coeff x = k * l.coeff x := by
  simp only [coeff, scale, Multiset.count_nsmul, Nat.cast_mul]
  ring

theorem pos_eq {l : Row α} {x : α} (h : 0 < l.coeff x) :
    (l.pos x : ℚ) = l.coeff x := by
  rw [coeff, sub_pos] at h
  rw [pos, Nat.cast_sub (by exact_mod_cast h.le), coeff]

theorem neg_eq {l : Row α} {x : α} (h : l.coeff x < 0) :
    (l.neg x : ℚ) = -l.coeff x := by
  rw [coeff, sub_neg] at h
  rw [neg, Nat.cast_sub (by exact_mod_cast h.le), coeff, neg_sub]

theorem balanced {l : Row α} (h : ∀ x, l.coeff x = 0) : l.give = l.take := by
  apply Multiset.ext.mpr
  intro x
  exact_mod_cast sub_eq_zero.mp (h x)

def shift (p : α → ℚ) (x : α) (z : ℚ) : α → ℚ :=
  fun y => if x = y then p y + z else p y

theorem load_shift (p : α → ℚ) (x : α) (z : ℚ) (A : Multiset α) :
    load (shift p x z) A = load p A + A.count x * z := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons y A ih =>
    rw [← Multiset.singleton_add, load_add, load_add, load_single, load_single, ih,
      Multiset.singleton_add, Multiset.count_cons]
    by_cases h : x = y <;> simp only [shift, h, ite_true, ite_false, Nat.cast_add, Nat.cast_one,
      Nat.cast_zero] <;> ring

theorem eval_shift (l : Row α) (p : α → ℚ) (x : α) (z r : ℚ) :
    l.eval (shift p x z) r = l.eval p r + l.coeff x * z := by
  simp only [eval, coeff, load_shift]
  ring

end Coefficients

/-- Removing the fictitious copies of the target-return rule leaves an
actual execution. The certificate tracks both input and output multisets. -/
def Certified (R : Rules α) (s t : α) (l : Row α) : Prop :=
  ∃ A B, Run R A B l.cost ∧ l.take = A + l.tests • {t} ∧ l.give = B + l.tests • {s}

namespace Certified

variable {R : Rules α} {s t : α} {l m : Row α}

theorem of_base {a : Move α} (h : a ∈ R) : Certified R s t (base a) := by
  exact ⟨a.take, a.give, Run.single _ h, by simp [base], by simp [base]⟩

theorem of_objective (R : Rules α) (s t : α) : Certified R s t (objective s t) := by
  exact ⟨0, 0, .refl _, by simp [objective, one_nsmul], by simp [objective, one_nsmul]⟩

theorem plus (h : Certified R s t l) (k : Certified R s t m) : Certified R s t (l.plus m) := by
  obtain ⟨A, B, hr, hl, hg⟩ := h
  obtain ⟨C, D, hu, hc, hd⟩ := k
  refine ⟨A + C, B + D, hr.add hu, ?_, ?_⟩
  · simp only [Row.plus, hl, hc, add_nsmul]
    ac_rfl
  · simp only [Row.plus, hg, hd, add_nsmul]
    ac_rfl

theorem scale (h : Certified R s t l) (n : ℕ) : Certified R s t (l.scale n) := by
  obtain ⟨A, B, hr, hl, hg⟩ := h
  refine ⟨n • A, n • B, hr.smul n, ?_, ?_⟩
  · simp only [Row.scale, hl, nsmul_add, Nat.mul_comm n l.tests, mul_nsmul]
  · simp only [Row.scale, hg, nsmul_add, Nat.mul_comm n l.tests, mul_nsmul]

/-- For a balanced certificate, padding the real execution by the fresh
source states restores its input reserve and produces the targets. -/
theorem reserve (h : Certified R s t l) (he : l.give = l.take) :
    ∃ Z, Run R (Z + l.tests • {s}) (Z + l.tests • {t}) l.cost := by
  obtain ⟨A, B, hr, hl, hg⟩ := h
  rw [hl, hg] at he
  exact ⟨A, he ▸ hr.right (l.tests • {s})⟩

end Certified

end Row

end QGCT.Batch
