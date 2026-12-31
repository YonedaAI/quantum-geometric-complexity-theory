module

public import QGCT.Quantum.SatMomentRetained

/-!
# A necessary simultaneous overhead for any pair of gate budgets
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

lemma threshold (q i m : ℕ) (hr : r ≤ q*64^i) :
    fee r 1 m ≤ 4 * 8^i * min 1 m + fee q (64^i) m := by
  by_cases hh : 64^i < m
  · rw [show fee q (64^i) m = min (q*64^i) (4*Nat.sqrt m) by rw [fee,ite_eq_left hh]]
    exact le_trans (le_min ((fee_le _ _ _).trans (by simpa using hr))
      (fee_root _ _ _)) (Nat.le_add_left _ _)
  rcases eq_zero_or_pos m with rfl|hm
  · simp [fee]
  have hs : Nat.sqrt m ≤ 8^i := by
    have ht := Nat.sqrt_le_sqrt (not_lt.mp hh)
    rw [show (64:ℕ)^i = (8^i)^2 by rw [← pow_mul,mul_comm i,pow_mul];rfl,
      sq,Nat.sqrt_eq] at ht
    exact ht
  rw [min_eq_left hm,mul_one]
  exact le_trans ((fee_root _ _ _).trans (Nat.mul_le_mul_left _ hs))
    (Nat.le_add_right _ _)

lemma shifted (C : Circuit signature L 1) (e : BitString n → BitString L)
    (P : Finset (Pins C)) (q i : ℕ) (hr : r ≤ q*64^i) :
    (∑ w ∈ signals C \ P, fee r 1 (least C e w univ)) ≤
      4 * 8^i * SatBand.clippedCost C e 1 P +
      ∑ w ∈ signals C \ P, fee q (64^i) (least C e w univ) := by
  unfold SatBand.clippedCost
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum (fun _ _ => threshold _ _ _ hr)

lemma log_bracket (hr : 0 < r) :
    64^(Nat.log 64 r) ≤ r ∧ r ≤ 64*64^(Nat.log 64 r) := by
  have ht := Nat.lt_pow_succ_log_self (by norm_num : 1 < 64) r
  rw [pow_succ'] at ht
  exact ⟨Nat.pow_log_le_self _ hr.ne',ht.le⟩

lemma dichotomy (hp : Projection e) (hc : Within C e r)
    (hr : 0 < r) (hn : r ≤ n) (hd : 98*r*(P.card+1) ≤ n) (hu : 64^u ≤ n) :
    n ≤ 16*8^u*SatBand.clippedCost C e 1 P ∨
    ∃ i ≤ Nat.log 8 n, n*2^u*4^i ≤ 256*SatBand.clippedCost C e (64^i) P := by
  by_cases hx : n ≤ 16*8^u*SatBand.clippedCost C e 1 P
  · exact Or.inl hx
  have hv : (n:ℝ) ≤ drift (response C e) := by rw [hc.1];exact parity_sensitivity _
  have hh := single hp hv (hc.slots hr hn) le_rfl P
  let k := Nat.log 8 n
  have hn' := hr.trans_le hn
  have hk : u ≤ k := (Nat.le_log_iff_pow_le (by norm_num : 1 < 8) hn'.ne').mpr
    ((Nat.pow_le_pow_left (by norm_num : 8 ≤ 64) _).trans hu)
  let q := 49*r/64^u+1
  have hu' : 0 < (64:ℕ)^u := by positivity
  have hx' : 49*r ≤ q*64^u :=
    ((Nat.div_lt_iff_lt_mul hu').mp (Nat.lt_succ_self (49*r/64^u))).le
  have hv' : q*64^u ≤ 32*8^k := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 8) n
    rw [pow_succ'] at ht
    unfold q k
    rw [add_mul,one_mul]
    linarith only [ht,hu,hd,Nat.div_mul_le_self (49*r) (64^u),
      Nat.zero_le (r*P.card),Nat.zero_le n]
  have hs := shifted C e P q u hx'
  have hz := weighted_bound hk hv' C e P
  obtain ⟨i,hi,hm⟩ := weighted_peak hk (fun i => SatBand.clippedCost C e (64^i) P)
  refine Or.inr ⟨i,(mem_Icc.mp hi).2,?_⟩
  have he := cancel_peak (d:=n) (x:=2*SatBand.clippedCost C e (64^i) P) hk
    (mem_Icc.mp hi).2
  rw [show 256 * SatBand.clippedCost C e (64^i) P =
      128 * (2*SatBand.clippedCost C e (64^i) P) by ring]
  apply he
  have ht : n ≤ 4 * ∑ w ∈ signals C \ P, fee q (64^u) (least C e w univ) := by
    linarith only [hh,hs,hx,hd]
  linarith only [Nat.mul_le_mul_left (8^k) ht,hz,hm]

lemma Tests.count (h : Tests C e r P R) (ha : ∀ x, e x ∘ a = x)
    (hr : 0 < r) (hn : r ≤ n) (hu : 64^u ≤ r)
    (hx : n ≤ 16*8^u*SatBand.clippedCost C e 1 P) :
    r^3 ≤ (factor*R)^6 := by
  have hh : r ≤ 128*R*8^u := by
    apply Nat.le_of_mul_le_mul_left _ (hr.trans_le hn)
    have hy := h.few ha hr hn 0 (Nat.zero_le _)
    rw [pow_zero] at hy
    linarith only [Nat.mul_le_mul_left r hx,Nat.mul_le_mul_left (8^u) hy]
  have ht : (8^u)^2 ≤ r := by
    rw [← pow_mul,mul_comm u,pow_mul]
    exact hu
  have hs : r ≤ (factor*R)^2 := by
    apply Nat.le_of_mul_le_mul_left _ hr
    unfold factor
    linarith only [Nat.pow_le_pow_left hh 2,Nat.mul_le_mul_left (R^2) ht,Nat.zero_le (r*R^2)]
  exact (Nat.pow_le_pow_left hs 3).trans_eq (by rw [← pow_mul])

lemma Tests.tail (h : Tests C e r P R) (ha : ∀ x, e x ∘ a = x)
    (hr : 0 < r) (hn : r ≤ n) (hu : r ≤ 64*64^u)
    (hi : i ≤ Nat.log 8 n) (hx : n*2^u*4^i ≤ 256*SatBand.clippedCost C e (64^i) P) :
    r^3 ≤ (factor*R)^6 := by
  have hs := Nat.pow_le_pow_left hx 6
  have h₁ : (2^u)^6 = (64:ℕ)^u := by rw [← pow_mul,mul_comm u,pow_mul];rfl
  have h₂ : (4^i)^6 = ((64:ℕ)^i)^2 := by
    rw [← pow_mul,mul_comm i,pow_mul,← pow_mul (64:ℕ),mul_comm i,pow_mul (64:ℕ)]
    rfl
  rw [mul_pow,mul_pow,h₁,h₂] at hs
  have hn' := hr.trans_le hn
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < n^6*(64^i)^2)
  unfold factor
  linarith only [Nat.mul_le_mul_left (r^2) hs,h.sixth ha hr hn i hi,
    Nat.mul_le_mul_left (r^2*n^6*(64^i)^2) hu,Nat.zero_le (R^6*n^6*(64^i)^2)]


theorem necessary {F : ℕ → Circuit signature L 1} (hp : Projection e)
    (hc : Within C e r) (hf : Benchmarks e s F) (h : Passes C e F D R)
    (hr : 0 < r) (hs : 0 < s) (hns : s ≤ n)
    (hn : 196*r*(D+1) ≤ n) : scale n r s D (factor*R) := by
  obtain ⟨P,hD,ht⟩ := h.tests hf
  obtain ⟨hh,_,hy⟩ := length_conditions hr hD hn
  obtain ⟨a,ha⟩ := SatReuse.selectors
    (g:=fun x => C.program.trace interpretation x (C.outputs 0)) hp (fun x => congrFun hc.1 x)
  obtain ⟨hl,hu⟩ := log_bracket hs
  refine ⟨ht.product ha hs hns hp hc hr hD hn,?_,ht.density ha hp hc hr hs hns hh hy⟩
  rcases dichotomy hp hc hr hh hy (hl.trans hns) with hx|⟨i,hi,hx⟩
  · exact ht.count ha hs hns hl hx
  exact ht.tail ha hs hns hu hi hx


end QGCT.Quantum.SatMoment
