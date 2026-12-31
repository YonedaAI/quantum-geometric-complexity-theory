module

public import QGCT.Masking.PositionCounting

/-!
# Position deficit and hidden width

Suppose there are at most 2^a prescribed pools on n input bits, each
with at most 2^(n−h) positions. One can hide an arbitrary m-bit truth
table whenever (4a+6n)m ≤ h². The reference cost is bounded by a
single polynomial in n, independently of these parameters.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Batch QGCT.Voting
open Cslib.Circuits.Boolean (interpretation)

namespace Positions

variable {n k m r a h : ℕ}

theorem choose_widths (hn : 0 < n) (hm : 0 < m) (hh : h ≤ n)
    (hf : (4*a+6*n)*m ≤ h^2) :
    ∃ k r, n = Width k m r ∧ m ≤ r ∧
      m+r+a + (n-h)*(k+1) < r*(k+1) := by
  have hp : 0 < h := by
    by_contra! hz
    have hu : 0 < (4*a+6*n)*m := by positivity
    rw [Nat.eq_zero_of_le_zero hz] at hf
    simp at hf
    omega
  let k := 2*(a+n)/h
  have hu : 2*(a+n) < (k+1)*h := by
    rw [mul_comm _ h]
    exact Nat.lt_mul_div_succ _ hp
  have hv : (k+1)*h ≤ 2*(a+n)+h := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hb : 2*((k+1)*m) ≤ h := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      2*((k+1)*m)*h = 2*((k+1)*h)*m := by ring
      _ ≤ (4*a+6*n)*m := Nat.mul_le_mul_right _ (by omega)
      _ ≤ h*h := by rwa [← sq]
  let r := n-(k+1)*m
  have he : n = Width k m r := by
    unfold r Width
    rw [Nat.succ_mul k m] at hb ⊢
    omega
  have hm' : m ≤ (k+1)*m := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hr : m ≤ r := by unfold r; omega
  have hs : 2*(n-h)+h ≤ 2*r := by unfold r; omega
  have ht := Nat.mul_le_mul_right (k+1) hs
  rw [add_mul,mul_assoc,mul_comm h,mul_assoc] at ht
  refine ⟨k,r,he,hr,?_⟩
  unfold Width at he
  omega

theorem sum_bound (F : Family n) (ha : F.card ≤ 2^a)
    (hs : ∀ D ∈ F, D.card ≤ 2^(n-h))
    (hc : m+r+a + (n-h)*(k+1) < r*(k+1)) :
    2^(m+r) * ∑ D ∈ F, D.card^(k+1) < (2^r)^(k+1) := by
  have hh : ∑ D ∈ F, D.card^(k+1) ≤ 2^a * (2^(n-h))^(k+1) := by
    calc
      _ ≤ ∑ _ ∈ F, (2^(n-h))^(k+1) := sum_le_sum fun D hd => Nat.pow_le_pow_left (hs D hd) _
      _ = F.card * (2^(n-h))^(k+1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ha
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ hh)
  rw [← mul_assoc,← pow_add,← pow_mul,← pow_add,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) hc

theorem width_gap (F : Family n) (ha : F.card ≤ 2^a) (hh : h ≤ n)
    (hs : ∀ D ∈ F, D.card ≤ 2^(n-h)) (hf : (4*a+6*n)*m ≤ h^2)
    (hn : n = 0 → m = 0) :
    ∃ f g, Matches F f g ∧ complexity interpretation (single g) ≤ budget n ∧
      ∀ s : ℕ, classExponent n s < 2^m → (s : ℝ) < maximumPrice {f} := by
  by_cases hm : m = 0
  · let g : BooleanFunction n := fun _ => false
    refine ⟨g,g,Matches.refl F g,?_,?_⟩
    · apply (Synthesis.const (s := inputs n) false).complexity_le.trans
      unfold budget positionCost
      omega
    intro s h
    simp [hm,classExponent] at h
  obtain ⟨k,r,rfl,hr,hc⟩ := choose_widths (by omega) (by omega : 0 < m) hh hf
  exact position_gap (by omega : 0 < m) hr F (sum_bound F ha hs hc)

def familyBits (F : Family n) := Nat.clog 2 F.card

def deficit (F : Family n) := n - Nat.clog 2 (F.sup Finset.card)

def hiddenWidth (F : Family n) := deficit F ^ 2 / (4 * familyBits F + 6*n)

theorem deficit_bound (F : Family n) (D : Pool n) (hd : D ∈ F) :
    D.card ≤ 2^(n - deficit F) := by
  have hl : F.sup Finset.card ≤ 2^n := by
    apply Finset.sup_le
    intro U _
    simpa [BitString] using card_le_univ U
  have he := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hl
  rw [deficit,Nat.sub_sub_self he]
  exact (le_sup (f := Finset.card) hd).trans (Nat.le_pow_clog (by decide) _)

theorem family_gap (F : Family n) :
    ∃ f g, Matches F f g ∧ complexity interpretation (single g) ≤ budget n ∧
      ∀ s : ℕ, classExponent n s < 2^hiddenWidth F → (s : ℝ) < maximumPrice {f} := by
  refine width_gap F (a := familyBits F) (Nat.le_pow_clog (by decide) _)
    (h := deficit F) (Nat.sub_le _ _) (deficit_bound F) (Nat.mul_div_le _ _) ?_
  intro hn
  subst n
  simp [hiddenWidth,deficit]

end Positions

end QGCT.Masking
