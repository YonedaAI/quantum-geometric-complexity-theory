module

public import QGCT.Spans.Omission
public import QGCT.Spans.Telescope

/-!
# Clipping every marginal above a common background
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

variable {S : Pool n}

def clip (r : Row n) (S : Pool n) (t : ℝ) : Row n where
  points := r.points
  value T := min t (r.value (T ∪ S) - r.value S)
  mono _ _ h := min_le_min le_rfl
    (sub_le_sub (r.mono (Set.union_subset_union h Set.Subset.rfl)) le_rfl)
  agree T f g h := by rw [Set.insert_union,Set.insert_union,r.agree _ h]

theorem clip_lower {t : ℝ} (r : Row n) (hs : inputs n ⊆ S) (ht : 0 ≤ t) :
    (clip r S t).value (inputs n) = 0 := by
  simp only [clip,Set.union_eq_self_of_subset_left hs,sub_self,min_eq_right ht]

theorem clip_marginal (r : Row n) (S T : Pool n) (t : ℝ) (g : BooleanFunction n) :
    (clip r S t).charge T g ≤ r.charge (T ∪ S) g := by
  have hh : r.value (T ∪ S) ≤ r.value (insert g (T ∪ S)) :=
    r.mono (Set.subset_insert _ _)
  simp only [Row.charge,clip,Set.insert_union]
  generalize r.value (T ∪ S) = a, r.value (insert g (T ∪ S)) = b at *
  rcases le_total t (a-r.value S) with h|h
  · rw [min_eq_left h,min_eq_left (by linarith : t ≤ b-r.value S)]
    linarith
  rw [min_eq_right h]
  linarith [min_le_right t (b-r.value S)]

def discount (m k : ℕ) (r : Row n) (S : Pool n) := 4^k * bill r S / 2^m

def limit (m k : ℕ) (r : Row n) (S : Pool n) :=
  max 0 (average r S - discount m k r S)

theorem discount_pos (m k : ℕ) (r : Row n) (S : Pool n) : 0 ≤ discount m k r S := by
  have hh := bill_pos r S
  unfold discount
  positivity

theorem limit_le (m k : ℕ) (r : Row n) (S : Pool n) : limit m k r S ≤ average r S :=
  max_le (average_pos _ _) (sub_le_self _ (discount_pos _ _ _ _))

def clipped (p : Model n I) (S : Pool n) (m k : ℕ) : Model n I where
  row i := clip (p.row i) S (limit m k (p.row i) S)
  step T o v h :=
    (sum_le_sum (s := univ) fun i _ => clip_marginal (p.row i) S T
      (limit m k (p.row i) S) (applyGate o v)).trans (p.step (T ∪ S) o v
        (fun j => Set.mem_union_left _ (h j)))

end QGCT.Spans
