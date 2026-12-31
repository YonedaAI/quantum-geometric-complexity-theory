module

public import QGCT.Quantum.SatMomentCompete

/-!
# Lower bounds from a finite list of optimal benchmarks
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

theorem few (ha : ∀ x, e x ∘ a = x) (hr : 0 < r) (hn : r ≤ n) (N : ℕ) :
    ∃ C : Circuit signature L 1, Within C e r ∧
      r * SatBand.clippedCost C e N ∅ ≤ 8*n*N := by
  obtain ⟨b,hb,hh,hx⟩ := approximate hr
  obtain ⟨H,hH,hl,hu,_⟩ := cover hb.pos (hh.trans hn) le_rfl
  obtain ⟨j,rfl⟩ := hb
  obtain ⟨k,rfl⟩ := hH
  rw [pow_one,mul_comm] at hl
  rw [pow_one,pow_one,mul_comm (2^j)] at hu
  have ht := ((SatBlock.singleton e (min N)).group
    (s:=N) (fun _ => min_le_left _ _) j).bank (s:=N) (fun _ => min_le_left _ _) k
  simp only [mul_one,mul_zero,zero_add] at ht
  obtain ⟨C,hC,hg,hp⟩ := ht.close ha (hr.trans_le hn) hl
  rw [amount_clipped] at hp
  refine ⟨C,⟨hC,?_⟩,?_⟩
  · have hs := Nat.le_mul_of_pos_right (2^k) (by positivity : 0 < 2^j)
    have hv := Nat.le_mul_of_pos_left n hr
    linarith only [hg,hs,hv,Nat.sub_le (2^k) 1,hu,
      Nat.mul_le_mul_left (2^k*2^j) hh,Nat.mul_le_mul_left r hu]
  have hv : SatBand.clippedCost C e N ∅ ≤ 2*2^k*N :=
    by linarith only [hp,Nat.mul_le_mul_right N (Nat.sub_le (2^k) 1)]
  linarith only [Nat.mul_le_mul_left r hv,Nat.mul_le_mul_right (2^k*N) hx,
    Nat.mul_le_mul_right N hu]

lemma Tests.few (h : Tests C e r P R) (ha : ∀ x, e x ∘ a = x)
    (hr : 0 < r) (hn : r ≤ n) (i : ℕ) (hi : i ≤ Nat.log 8 n) :
    r * SatBand.clippedCost C e (64^i) P ≤ 8*R*n*(64^i) := by
  obtain ⟨B,hB,ht⟩ := SatMoment.few ha hr hn (64^i)
  linarith only [Nat.mul_le_mul_left r (h i hi B hB),Nat.mul_le_mul_left R ht]

lemma Tests.cubic (h : Tests C e r P R) (ha : ∀ x, e x ∘ a = x)
    (hr : 0 < r) (hn : r ≤ n) (i : ℕ) (hi : i ≤ Nat.log 8 n) :
    r * SatBand.clippedCost C e (64^i) P ^ 3 ≤ 8192*R^3*n^3*(64^i) := by
  rcases le_total r (64^i) with hN|hN
  · obtain ⟨B,hB,hg,ht⟩ := SatBlock.cost ha hr hn hN
    linarith only [Nat.mul_le_mul_left r (Nat.pow_le_pow_left (h i hi B ⟨hB,hg⟩) 3),
      Nat.mul_le_mul_left (R^3) ht]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hr 2)
  linarith only [Nat.pow_le_pow_left (h.few ha hr hn i hi) 3,
    Nat.mul_le_mul_left (R^3*n^3*(64^i)) (Nat.pow_le_pow_left hN 2),Nat.zero_le (R^3*n^3*(64^i)*r^2)]

lemma Tests.sixth (h : Tests C e r P R) (ha : ∀ x, e x ∘ a = x)
    (hr : 0 < r) (hn : r ≤ n) (i : ℕ) (hi : i ≤ Nat.log 8 n) :
    r^2 * SatBand.clippedCost C e (64^i) P ^ 6 ≤ 8192^2 * R^6 * n^6 * (64^i)^2 := by
  have hx := Nat.pow_le_pow_left (h.cubic ha hr hn i hi) 2
  linarith only [hx]


/-- Conditions on the incumbent rate r, rival rate s, deletion
budget D and multiplicative overhead R. -/
def scale (n r s D R : ℕ) : Prop :=
  s^2*n ≤ r*(D+1)*R^6 ∧ s^3 ≤ R^6 ∧ s ≤ r*R

def factor : ℕ := 1048576

lemma length_conditions (hr : 0 < r) (hD : P.card ≤ D) (hn : 196*r*(D+1) ≤ n) :
    r ≤ n ∧ 64 ≤ n ∧ 98*r*(P.card+1) ≤ n := by
  have hh : 196*r ≤ n := (Nat.le_mul_of_pos_right (196*r) (Nat.succ_pos D)).trans hn
  exact ⟨by omega,by omega,le_trans
    (Nat.mul_le_mul (by omega : 98*r ≤ 196*r) (Nat.add_le_add_right hD 1)) hn⟩

lemma Tests.product (h : Tests C e s P R) (ha : ∀ x, e x ∘ a = x)
    (hs' : 0 < s) (hns : s ≤ n) (hp : Projection e)
    (hc : Within C e r) (hr : 0 < r) (hD : P.card ≤ D)
    (hn : 196*r*(D+1) ≤ n) : s^2*n ≤ r*(D+1)*(factor*R)^6 := by
  obtain ⟨hh,hb,hy⟩ := length_conditions hr hD hn
  have h₀ := hr.trans_le hh
  have hv : 2*C.size+n ≤ 49*r*n := by
    linarith only [hc.2,Nat.le_mul_of_pos_left n hr]
  have hs : 2*((P.card+1)*(2*C.size+n)) ≤ n^2 := by
    linarith only [Nat.mul_le_mul_right n hy,Nat.mul_le_mul_left (P.card+1) hv]
  have hd : (n:ℝ) ≤ drift (response C e) := by rw [hc.1];exact parity_sensitivity _
  obtain ⟨i,hi',hi⟩ := sixth_power hb hp hd hs
  have hu : n^8 * (64^i)^2 ≤ 128^7*((D+1)*(49*r*n))*
      (SatBand.clippedCost C e (64^i) P)^6 :=
    hi.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.add_le_add_right hD _) hv)))
  have hx := h.sixth ha hs' hns i hi'
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < n^7*(64^i)^2)
  unfold factor
  linarith only [Nat.mul_le_mul_left (s^2) hu,Nat.mul_le_mul_left (r*n*(D+1)) hx,
    Nat.zero_le (n^7*(64^i)^2*r*(D+1)*R^6)]


lemma Tests.density (h : Tests C e s P R) (ha : ∀ x, e x ∘ a = x)
    (hp : Projection e) (hc : Within C e r)
    (hr : 0 < r) (hs : 0 < s) (hns : s ≤ n) (hn : r ≤ n) (hd : 98*r*(P.card+1) ≤ n) :
    s ≤ r*(factor*R) := by
  have hv : (n:ℝ) ≤ drift (response C e) := by rw [hc.1];exact parity_sensitivity _
  have hh := single hp hv (hc.slots hr hn) le_rfl P
  have hq : ∀ m, fee (49*r) 1 m ≤ (49*r)*min 1 m := by
    intro m
    rcases eq_zero_or_pos m with rfl|hm
    · simp [fee]
    rw [min_eq_left hm]
    exact fee_le _ _ _
  have hx := sum_le_sum (s:=signals C \ P) fun w _ => hq (least C e w univ)
  rw [← mul_sum] at hx
  have hy : n ≤ 98*r*SatBand.clippedCost C e 1 P := by
    unfold SatBand.clippedCost
    linarith only [hh,hx,hd]
  have ht := h.few ha hs hns 0 (Nat.zero_le _)
  rw [pow_zero] at ht
  apply Nat.le_of_mul_le_mul_right _ (hr.trans_le hn)
  unfold factor
  linarith only [Nat.mul_le_mul_left s hy,Nat.mul_le_mul_left r ht,Nat.zero_le (n*r*R)]


end QGCT.Quantum.SatMoment
