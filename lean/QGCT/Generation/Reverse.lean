module

public import QGCT.Generation.Cyclic

/-!
# Running the clock in either direction

The exact degree falls from 2n−2 to n. For an even period only
one antipode is most expensive. For an odd period there are two.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix Finset

namespace QGCT.Generation

variable {n : ℕ} [NeZero n]

def distance (i : ZMod n) := min i.val (n - i.val)

theorem distance_neg (i : ZMod n) : distance (-i) = distance i := by
  rw [distance,distance,ZMod.neg_val]
  split
  next h => simp [h]
  have := i.val_lt
  omega

theorem distance_step (i : ZMod n) : distance (1+i) ≤ 1 + distance i := by
  by_cases hn : n = 1
  · have h := (1+i).val_lt
    unfold distance
    omega
  rw [distance,distance,ZMod.val_add,ZMod.val_one'' hn]
  have := i.val_lt
  by_cases hl : 1 + i.val < n
  · rw [Nat.mod_eq_of_lt hl]
    omega
  rw [show 1 + i.val = n by omega,Nat.mod_self]
  omega

def reversible (n : ℕ) [NeZero n] : Travel (ZMod n) Bool where
  move b := if b then -1 else 1
  cost _ := 1
  dist := distance
  zero := by simp [distance]
  triangle b i := by
    cases b
    · exact distance_step i
    change distance (-1 + i) ≤ _
    rw [← distance_neg,neg_add,neg_neg]
    exact (distance_step (-i)).trans_eq (by rw [distance_neg])
  path i := by
    by_cases hi : i.val ≤ n - i.val
    · refine ⟨List.replicate i.val false,?_,?_⟩
      · simp [List.map_replicate,nsmul_eq_mul]
      simp [distance,min_eq_left hi,spend,List.map_replicate]
    refine ⟨List.replicate (-i).val true,?_,?_⟩
    · simp [List.map_replicate,nsmul_eq_mul]
    have hz : i ≠ 0 := by rintro rfl; simp at hi
    simp [distance,min_eq_right (le_of_not_ge hi),spend,List.map_replicate,ZMod.neg_val,hz]

theorem distance_pair {i j : ZMod n} (hne : i ≠ j) : distance i + distance j ≤ n-1 := by
  have := (ZMod.val_injective n).ne hne
  have := i.val_lt
  have := j.val_lt
  unfold distance
  omega

theorem two_far (hn : 2 ≤ n) :
    ∃ i j : ZMod n, i ≠ j ∧ distance i + distance j = n-1 := by
  refine ⟨↑(n/2),-↑((n-1)/2),?_,?_⟩
  · intro he
    have hz : ((↑(n/2) : ZMod n) + ↑((n-1)/2)) = 0 := by rw [he,neg_add_cancel]
    rw [← Nat.cast_add] at hz
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_zero,ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  rw [distance_neg,distance,distance,ZMod.val_natCast_of_lt (by omega),
    ZMod.val_natCast_of_lt (by omega)]
  omega

theorem reverse_price {W : Type*} [Fintype W] [DecidableEq W] {U : Matrix W W ℂ} {v : W → ℂ}
    (hn : 2 ≤ n) (hc : Fintype.card W = n) (hu : Uᴴ * U = 1)
    (hv : Invariants.Cyclic U v n) :
    IsLeast {d | spans (turns U) v (reversible n) 1 d} n := by
  obtain ⟨i,j,hij,he⟩ := two_far hn
  have hm (a b : ZMod n) (h : a ≠ b) : distance a + distance b ≤ distance i + distance j :=
    (distance_pair h).trans_eq he.symm
  have h := (regular_cycle hc hu hv).price (reversible n) 1 i j hij hm
  rwa [show (reversible n).dist i + 1 + (reversible n).dist j = n from
    (show distance i + 1 + distance j = n by omega)] at h

end QGCT.Generation
