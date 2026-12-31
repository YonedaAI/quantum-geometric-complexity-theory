module

public import QGCT.Submodular.Squares
public import QGCT.Submodular.Code

/-!
# A concave correction turns one-sided coding estimates into exact prices

The correction equals L times the area removed by stripping m rows
and columns off an M by M square. Its second difference absorbs the
coding error. At size M the corrected value saturates automatically.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace QGCT.Balance

variable {X : Type*} [DecidableEq X] {M L : ℕ} {k : Finset X → ℕ}

def area (M L m : ℕ) := L * (M^2 - (M-m)^2)

def raw (M L : ℕ) (k : Finset X → ℕ) (s : Finset X) := k s + area M L s.card

def repair (M L : ℕ) (k : Finset X → ℕ) (s : Finset X) :=
  min (L*M^2) (raw M L k s)

lemma area_add (M L m : ℕ) : area M L m + L*(M-m)^2 = L*M^2 := by
  rw [area, ← Nat.left_distrib, Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.sub_le M m) 2)]

lemma area_step {m : ℕ} (h : m < M) :
    area M L (m+1) = area M L m + L*(2*(M-(m+1))+1) := by
  apply Nat.add_right_cancel (m := L * (M-(m+1))^2)
  rw [area_add]
  have he : M-m = M-(m+1)+1 := by omega
  have hu := area_add M L m
  rw [he] at hu
  linarith only [hu]

lemma area_lower {m : ℕ} (h : m < M) : area M L m + L ≤ area M L (m+1) := by
  rw [area_step h]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _

lemma area_upper {m : ℕ} (h : m < M) : area M L (m+1) ≤ area M L m + L*(2*M) := by
  rw [area_step h]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

lemma area_cross {m : ℕ} (h : m+1 < M) :
    area M L m + area M L (m+1+1) + 2*L = area M L (m+1) + area M L (m+1) := by
  rw [area_step h, area_step (show m < M from by omega)]
  rw [show M-(m+1) = M-(m+1+1)+1 from by omega]
  ring

omit [DecidableEq X] in
theorem saturated {s : Finset X} (hs : M ≤ s.card) :
    repair M L k s = L*M^2 := by
  simp [repair, raw, area, Nat.sub_eq_zero_of_le hs]

omit [DecidableEq X] in
theorem repair_le (s : Finset X) : repair M L k s ≤ L*M^2 := min_le_left _ _

theorem raw_increases {s : Finset X} {x : X} (hs : s.card < M) (hx : x ∉ s)
    (hk : k s ≤ k (insert x s) + L) : raw M L k s ≤ raw M L k (insert x s) := by
  rw [raw, raw, card_insert_of_notMem hx]
  have := area_lower (L := L) hs
  omega

theorem repair_squares
    (hd : ∀ s : Finset X, s.card < M → ∀ x ∉ s, k s ≤ k (insert x s) + L)
    (hc : ∀ s : Finset X, s.card < M → ∀ x ∉ s, ∀ y ∉ s,
      k s + k (insert x (insert y s)) ≤ k (insert x s) + k (insert y s) + 2*L) :
    Squares (repair M L k) where
  grow s x := by
    by_cases hx : x ∈ s
    · rw [insert_eq_of_mem hx]
    by_cases hm : s.card < M
    · exact min_le_min le_rfl (raw_increases hm hx (hd s hm x hx))
    · rw [saturated (s := insert x s) (by rw [card_insert_of_notMem hx]; omega)]
      exact repair_le _
  cross s x y hx hy hxy := by
    have hx' := card_insert_of_notMem hx
    have hy' := card_insert_of_notMem hy
    by_cases hm : s.card+1 < M
    · have h' : s.card < M := by omega
      refine cap_square (raw_increases h' hx (hd s h' x hx)) (raw_increases h' hy (hd s h' y hy)) ?_
      unfold raw
      rw [card_insert_of_notMem (show x ∉ insert y s by simp [hxy,hx]), hx', hy']
      have h₁ := area_cross (L := L) hm
      have h₂ := hc s h' x hx y hy
      omega
    rw [saturated (s := insert x s) (by omega), saturated (s := insert y s) (by omega)]
    exact Nat.add_le_add (repair_le _) (repair_le _)

theorem repair_step {s : Finset X} {x : X}
    (hk : s.card < M → k (insert x s) ≤ k s + L) :
    repair M L k (insert x s) ≤ repair M L k s + L*(2*M+1) := by
  by_cases hx : x ∈ s
  · rw [insert_eq_of_mem hx]
    exact Nat.le_add_right _ _
  by_cases hm : s.card < M
  · have hr : raw M L k (insert x s) ≤ raw M L k s + L*(2*M+1) := by
      rw [raw, raw, card_insert_of_notMem hx, Nat.left_distrib, Nat.mul_one]
      have := area_upper (L := L) hm
      specialize hk hm
      omega
    unfold repair
    omega
  rw [saturated (le_of_not_gt hm)]
  exact le_trans (repair_le _) (Nat.le_add_right _ _)

end QGCT.Balance
