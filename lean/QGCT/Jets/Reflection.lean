module

public import QGCT.Jets.Axis

/-!
# Reflecting the frequency axis

A sum of fewer than d frequencies creates a non-isolated point
at order d once missing slots can be filled by quantities tending
to zero. This deals with collisions across polynomial degrees.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

variable {a b : ℕ → ℝ} {C t : ℝ} {d : ℕ}

theorem reflect_total (he : ∀ k, b k = 1 - a k / C) (l : List ℕ) :
    total b l = l.length - total a l / C := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [total_cons,total_cons,he,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem Approach.unfilled (h : Approach b) {l : List ℕ} (hl : l.length < d) :
    ¬Isolated b d (total b l + (d-l.length : ℕ)) := by
  intro hi
  let r := d-l.length
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by unfold r; omega)
  have hs : Tendsto (fun j => total b l + r * b j) atTop (𝓝 (total b l + (r:ℝ))) := by
    simpa only [mul_one] using (h.limit.const_mul (r:ℝ)).const_add (total b l)
  obtain ⟨j,hj⟩ := (hs.eventually hi).exists
  have he : Rep b d (total b l + r*b j) :=
    ⟨l++List.replicate r j,by simp [r]; omega,by
      rw [total_append]
      simp [total,List.sum_replicate,nsmul_eq_mul]⟩
  exact (mul_lt_of_lt_one_right hp (h.hi j)).ne (add_left_cancel (hj he))

def reflectAxis (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (b : ℕ → ℝ) (hb : Approach b) (C : ℝ) (he : ∀ k, b k = 1 - a k/C) : Axis where
  unit := ordinary_unit
  freq := a
  ok d t := 0 ≤ t ∧ Good b d (d-t/C)
  lo := ha
  base := ⟨le_rfl,by simpa using good_zero b⟩
  pos h := h.1
  lower := by
    rintro d t ht j hj ⟨l,hl,rfl⟩
    apply hb.unfilled (show l.length < d by omega)
    rw [reflect_total he,Nat.cast_sub (show l.length ≤ d by omega)]
    convert ht.2.1 using 1
    ring
  extend := by
    intro d t ht
    filter_upwards [hb.extend ht.2] with k hk
    refine ⟨⟨add_nonneg ht.1 (ha k),?_⟩,?_⟩
    · rw [show ((d+1:ℕ):ℝ) - (t+a k)/C = (d:ℝ) - t/C + b k by
        rw [he]; push_cast; ring]
      exact hk.1
    intro l hl hsum
    apply hk.2 l hl
    rw [reflect_total he,hl,hsum,he]
    push_cast
    ring

end QGCT.Jets
