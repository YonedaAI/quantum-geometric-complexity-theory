module

public import QGCT.Masking.QueryPairsLate

/-!
# The worst detectable order is proportional to circuit entropy

For every sufficiently large ambient width n and every budget s
between 6n and the specified fraction of the counting range, one
common candidate forces Ω(s log s) even for one-cycle coherent
detection. The entropy upper bound works simultaneously for all
detectable candidates in either model.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Pairs

open Witness PlaceGram
open Interpolation (bits bits_scale)

variable {K C m n s q : ℕ}

def volume (s : ℕ) := s * Nat.log 2 s

structure Window (n s C : ℕ) : Prop where
  small : cost s ≤ 2 * volume s
  upper : ∀ x, (Gains (Table.circuits n s) (cost s) x ↔ Visible (Table.circuits n s) x) ∧
    (Possible (cloud (Table.circuits n s)) x (cost s) ↔ x ∉ cloud (Table.circuits n s))
  lower : ∃ x, Visible (Table.circuits n s) x ∧
    ¬ Possible (cloud (Table.circuits n s)) x (2*(volume s/C)) ∧
    ¬ Gains (Table.circuits n s) (volume s/C) x

theorem volume_bounds (hs : 2^16 ≤ s) : s ≤ volume s ∧ cost s ≤ 2 * volume s := by
  have hh := Nat.le_log_of_pow_le (by decide : 1 < 2) hs
  exact ⟨Nat.le_mul_of_pos_right _ (by omega),by
    unfold cost volume
    linarith only [Nat.mul_le_mul_left s hh]⟩

theorem dimension (hs : 2^16 ≤ s) (hn : 64 * volume s ≤ 2^n) :
    ∃ m, m = Nat.log 2 (volume s)+5 ∧ m+1 ≤ n ∧
      2*volume s ≤ 2^m ∧ 16*volume s ≤ 2^(m+1) := by
  let l := Nat.log 2 (volume s)
  have hl : 0 < volume s := (by omega : 0 < s).trans_le (volume_bounds hs).1
  have hv : 2^l ≤ volume s := Nat.pow_log_le_self _ hl.ne'
  have hu : volume s < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hu
  refine ⟨l+5,rfl,?_,?_,?_⟩
  · apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_succ,pow_add]
    omega
  · rw [pow_add]
    omega
  rw [pow_succ,pow_add]
  omega

theorem shallow (hm : 16 ≤ m) (hs : 6*m ≤ s)
    (hb : 16*volume s ≤ 2^m) (hl : m = Nat.log 2 (volume s)+6)
    (ha : ∀ s : ℕ, 6*m ≤ s → bits m s ≤ 2^m → ∀ q,
      C * Entropy.gap m s * q ≤ bits m s → Faces (fun f => f ∈ Table.circuits m s) q) :
    Faces (fun f => f ∈ Table.circuits m s) (2*(volume s/(14*C))) := by
  obtain ⟨h₁,h₂⟩ := bits_scale hm (by omega : m+1 ≤ s)
  change volume s ≤ _ at h₁
  have hu : bits m s ≤ 2^m := (Nat.le_succ _).trans (h₂.trans (by rwa [mul_assoc]))
  have hg : Entropy.gap m s ≤ 7 := by
    unfold Entropy.gap
    have := Nat.log_mono_right (b := 2) h₁
    omega
  apply ha _ hs hu
  apply le_trans _ h₁
  apply le_trans _ (Nat.mul_div_le (volume s) (14*C))
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by linarith only [Nat.mul_le_mul_left C hg])

theorem uniform :
    ∃ C, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 6*n ≤ s → 64*volume s ≤ 2^n → Window n s C := by
  obtain ⟨C,hC,h⟩ := Entropy.uniform_faces
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨14*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2^16),eventually_ge_atTop (2^N)] with n hn hn'
  intro s hs hu
  have hh : 2^16 ≤ s := by omega
  obtain ⟨hs',he⟩ := volume_bounds hh
  obtain ⟨m,hm,hf,hg,hb⟩ := dimension hh hu
  have hw : 16 ≤ m+1 := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) (hh.trans hs')
    omega
  have hN' : N ≤ m+1 := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) (hn'.trans ((by omega : n ≤ s).trans hs'))
    omega
  have ha := shallow hw (by omega : 6*(m+1) ≤ s) hb (by omega) (hN _ hN')
  have hnc : 0 < n := by omega
  have hl := (counts hnc (by omega : 2*n ≤ s)).2.trans
    (Nat.pow_le_pow_right (by decide) (he.trans hg))
  refine ⟨he,fun _ => complete hnc (by omega) le_rfl,?_⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hf
  exact late hl ha

end Coherent.Pairs

end QGCT.Masking
