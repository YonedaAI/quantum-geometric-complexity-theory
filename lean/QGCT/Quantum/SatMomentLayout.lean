module

public import QGCT.Quantum.SatMomentNecessary

/-!
# Joint choice of group count, inner and outer block widths
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatMoment

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched SatBlock SatConditional
open scoped Classical BigOperators

variable {n L b c d g h i j k l m p q r s t u w z D H M N R : ℕ}
    {e : BitString n → BitString L} {a : Fin n → Fin L}
    {C : Circuit signature L 1} {P : Finset (Pins C)} {η : ℕ → ℕ}

def Allowance (n r w b R : ℕ) :=
  r ≤ 8*R*w ∧ r*b ≤ 32*R^3 ∧ r*b^2 ≤ 64*n*R^2

lemma group_count (D : ℕ) :
    ∃ H, Dyadic H ∧ (H = 1 ∨ 4*H ≤ D) ∧ H ≤ D+1 ∧ D+1 ≤ 8*H := by
  by_cases hD : 4 ≤ D
  · obtain ⟨H,hH,hs,hl⟩ := approximate (show 0 < D/4 by omega)
    rcases lt_or_eq_of_le hl with hx|hx
    · exact ⟨H,hH,Or.inr (by omega),by omega,by omega⟩
    obtain ⟨i,hi⟩ := hH
    exact ⟨2*H,⟨i+1,by rw [pow_succ',hi]⟩,Or.inr (by omega),by omega,by omega⟩
  exact ⟨1,⟨0,rfl⟩,Or.inl rfl,by omega,by omega⟩

lemma inner_width (hr : 0 < r) :
    ∃ u : ℕ, (8^u)^2 ≤ r ∧ r ≤ 64*(8^u)^2 := by
  use Nat.log 64 r
  rw [← pow_mul,mul_comm (Nat.log 64 r),pow_mul]
  exact log_bracket hr

lemma outer_width (hr : 0 < r) (hH : 0 < H) (hw : 0 < w) :
    ∃ l : ℕ, n ≤ H*r*(8^l*w)^2 ∧
      (H*r*(8^l*w)^2 ≤ 64*n ∨ 8^l*w = w) := by
  rcases le_total n (H*r*w^2) with hx|hx
  · exact ⟨0,by simpa using hx,Or.inr (by simp)⟩
  obtain ⟨c,⟨l,rfl⟩,hl,hu,_⟩ := cover (by positivity) hx (by decide : 1 ≤ 6)
  have hv : (8^l)^2 = ((2:ℕ)^l)^6 := by
    rw [← pow_mul,mul_comm l,pow_mul,← pow_mul (2:ℕ),mul_comm l,pow_mul (2:ℕ)]
    rfl
  rw [show (2:ℕ)^6 = 64 by norm_num] at hu
  use l
  rw [mul_pow,hv]
  exact ⟨by linarith only [hl],Or.inl (by linarith only [hu])⟩

lemma smaller (hr : 0 < r) (hn : 196*r*H ≤ n)
    (hw : w ≤ r) (hx : H*r*b^2 ≤ 64*n ∨ b = w) :
    H*b ≤ n := by
  rcases hx with hx|hx
  · by_contra! hu
    have ht : 64*H ≤ n :=
      (Nat.mul_le_mul_right H (by omega : 64 ≤ 196*r)).trans hn
    have hh := Nat.le_mul_of_pos_right (H*b^2) hr
    linarith only [Nat.pow_lt_pow_left hu (by decide : 2 ≠ 0),
      Nat.mul_le_mul_right n ht,Nat.mul_le_mul_left H hx,Nat.mul_le_mul_left H hh]
  have ht := hx.trans_le hw
  linarith only [hn,Nat.mul_le_mul_left H ht,Nat.zero_le (r*H)]


lemma allowance (hr : 0 < r) (hH : 0 < H) (hn : s ≤ n)
    (hw : w^2 ≤ min s (r^2)) (hw' : min s (r^2) ≤ 64*w^2)
    (hx : H*r*b^2 ≤ 64*n ∨ b = w)
    (hD : D+1 ≤ 8*H) (hR : scale n r s D R) :
    Allowance n s w b R := by
  have hs : s ≤ R^2 := by
    by_contra! h
    have ht := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
    linarith only [hR.2.1,ht]
  have ht : w^2 ≤ s := hw.trans (min_le_left _ _)
  refine ⟨?_,?_,?_⟩
  · rcases le_total s (r^2) with h|h
    · rw [min_eq_left h] at hw'
      by_contra! ht
      linarith only [Nat.pow_lt_pow_left ht (by decide : 2 ≠ 0),Nat.mul_le_mul hs hw']
    rw [min_eq_right h] at hw'
    have he : r ≤ 8*w := by
      by_contra! hh
      linarith only [Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0),hw']
    linarith only [hR.2.2,Nat.mul_le_mul_right R he]
  · by_contra! h
    have hu := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    rcases hx with hx|rfl
    · linarith only [Nat.mul_lt_mul_of_pos_left hu (Nat.mul_pos hH hr),
        Nat.mul_le_mul_left (s^2) hx,hR.1,Nat.mul_le_mul_right (r*R^6) hD,
        Nat.zero_le (H*r*R^6)]
    linarith only [hu,hR.2.1,Nat.mul_le_mul_left (s^2) ht,Nat.zero_le (R^6)]
  have hb : b^2 ≤ 64*n := by
    rcases hx with hx|rfl
    · exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos hH hr)).trans hx
    omega
  linarith only [Nat.mul_le_mul hs hb]

structure Layout (n r s D R u l H m : ℕ) : Prop where
  groups : Dyadic H
  width : Dyadic m
  erase : H = 1 ∨ 4*H ≤ D
  small : H ≤ n
  base : 8^u ≤ r
  cover : n ≤ H*(m*(8^l*8^u))
  upper : H*(m*(8^l*8^u)) ≤ 2*n
  outer : m ≤ 2*r*(8^l*8^u)
  budget : Allowance n s (8^u) (8^l*8^u) R

theorem layout (hr : 0 < r) (hs' : 0 < s) (hns : s ≤ n) (hn : 196*r*(D+1) ≤ n) (hR : scale n r s D R) :
    ∃ u l H m, Layout n r s D R u l H m := by
  obtain ⟨H,hH,he,h₁,h₂⟩ := group_count D
  have hs := (Nat.mul_le_mul_left (196*r) h₁).trans hn
  have hh := (Nat.le_mul_of_pos_left H (by omega : 0 < 196*r)).trans hs
  obtain ⟨u,hw,hw'⟩ := inner_width (show 0 < min s (r^2) by positivity)
  have hu : 8^u ≤ r := by
    by_contra! h
    exact (not_lt_of_ge (hw.trans (min_le_right _ _)))
      (Nat.pow_lt_pow_left h (by decide))
  obtain ⟨l,hl,hx⟩ := outer_width (n:=n) hr hH.pos (w:=8^u) (by positivity)
  have ht := smaller hr hs hu hx
  have hp := hH.pos
  obtain ⟨m,hm,h₃,h₄,_⟩ := cover (by positivity) ht le_rfl
  rw [pow_one] at h₃
  rw [pow_one,pow_one] at h₄
  refine ⟨u,l,H,m,hH,hm,he,hh,hu,?_,?_,?_,allowance hr hp hns hw hw' hx h₂ hR⟩
  · linarith only [h₃]
  · linarith only [h₄]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < H * (8^l*8^u))
  linarith only [h₄,hl]



end QGCT.Quantum.SatMoment
