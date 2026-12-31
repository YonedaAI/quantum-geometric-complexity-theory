module

public import QGCT.Quantum.SatMomentGroups

/-!
# One fixed circuit and deletion set against all rivals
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

variable {X Y Z : ℕ}

lemma rescale (C : Circuit signature L 1) (e : BitString n → BitString L) (h : N ≤ M) :
    N*SatBand.clippedCost C e M ∅ ≤ M*SatBand.clippedCost C e N ∅ := by
  unfold SatBand.clippedCost
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun w _ => ?_
  generalize least C e w univ = k
  rcases le_total k N with hk|hk
  · rw [min_eq_right hk,min_eq_right (hk.trans h)]
    exact Nat.mul_le_mul_right _ h
  rw [min_eq_left hk,mul_comm M]
  exact Nat.mul_le_mul_left _ (min_le_left _ _)

lemma inactive (h : SatBand.clippedCost C e N P < N) :
    SatBand.clippedCost C e N P = SatBand.totalCost C e P := by
  unfold SatBand.clippedCost SatBand.totalCost
  refine sum_congr rfl fun w hw => min_eq_right ?_
  have hh := single_le_sum (f:=fun v => min N (least C e v univ)) (fun _ _ => Nat.zero_le _) hw
  have ht := hh.trans_lt h
  omega

lemma base_lower (hp : Projection e) (hc : Within C e r) (hr : 0 < r) (hn : 196*r ≤ n) :
    n ≤ 4*SatBand.clippedCost C e (49*r) ∅ := by
  have hs : 1024*r*((∅ : Finset (Pins C)).card+1)^3*(49*r)^2 ≤ n^3 := by
    simp only [card_empty,zero_add,one_pow]
    linarith only [Nat.pow_le_pow_left hn 3,Nat.zero_le (r^3)]
  have hh := hc.cost hp hr (by omega) le_rfl hs
  by_contra! hx
  have ht := Nat.pow_lt_pow_left hx (by decide : 3 ≠ 0)
  linarith only [hh,Nat.mul_lt_mul_of_pos_left ht hr,
    Nat.zero_le (r * SatBand.clippedCost C e (49*r) ∅ ^ 3)]

theorem trichotomy (hp : Projection e) (hc : Within C e r) (hr : 0 < r)
    (hn : 196*r ≤ n) (N : ℕ) :
    n*N ≤ 196*r*SatBand.clippedCost C e N ∅ ∨
    n^3*N ≤ 1024*r*SatBand.clippedCost C e N ∅ ^ 3 ∨
    n^3 ≤ 1024*r*SatBand.clippedCost C e N ∅ ^ 2 := by
  rcases le_total N (49*r) with hN|hN
  · exact Or.inl (by linarith only [rescale C e hN,
      Nat.mul_le_mul_right N (base_lower hp hc hr hn)])
  refine Or.inr ?_
  by_cases hh : 1024*r*N^2 ≤ n^3
  · exact Or.inl (hc.cost hp hr (by omega) hN (by simpa using hh))
  refine Or.inr ?_
  rcases le_or_gt N (SatBand.clippedCost C e N ∅) with hx|hx
  · exact le_trans (not_le.mp hh).le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 2))
  rw [inactive hx]
  have ht := hc.total hp hr (by omega) (E:=∅) (by simpa using hn)
  simp only [card_empty,zero_add,mul_one] at ht
  exact ht.trans (Nat.mul_le_mul_right _ (by omega))

def Budget (C : Circuit signature L 1) (e : BitString n → BitString L)
    (P : Finset (Pins C)) (w b : ℕ) :=
  ∀ N : ℕ,
    w * SatBand.clippedCost C e N P ≤ 144*n*N ∧
    SatBand.clippedCost C e N P ^ 3 ≤ 8*N*(144*n)^3*b ∧
    SatBand.clippedCost C e N P ≤ 144*n*b

lemma compare {x y : ℕ} (hl : Allowance n r w b R) (hw : 0 < w) (hn : 0 < n)
    (hx : w*x ≤ 144*n*N ∧ x^3 ≤ 8*N*(144*n)^3*b ∧ x ≤ 144*n*b)
    (hy : n*N ≤ 196*r*y ∨ n^3*N ≤ 1024*r*y^3 ∨ n^3 ≤ 1024*r*y^2) :
    x ≤ factor*R*y := by
  unfold factor
  rcases hy with hy|hy|hy
  · apply Nat.le_of_mul_le_mul_left _ hw
    linarith only [hx.1,hy,Nat.mul_le_mul_right y hl.1,Nat.zero_le (w*R*y)]
  · by_contra! ht
    have hs := Nat.pow_lt_pow_left ht (by decide : 3 ≠ 0)
    linarith only [hx.2.1,Nat.mul_le_mul_right b hy,Nat.mul_le_mul_right (y^3) hl.2.1,
      hs,Nat.zero_le (R^3*y^3)]
  by_contra! ht
  have hs := Nat.pow_lt_pow_left ht (by decide : 2 ≠ 0)
  linarith only [Nat.mul_lt_mul_of_pos_left hs hn,Nat.mul_le_mul_left n
    (Nat.pow_le_pow_left hx.2.2 2),Nat.mul_le_mul_right (b^2) hy,
    Nat.mul_le_mul_right (y^2) hl.2.2,Nat.zero_le (n*R^2*y^2)]

theorem Budget.competes (h : Budget C e P w b) (hp : Projection e)
    (hl : Allowance n r w b R) (hw : 0 < w) (hr : 0 < r) (hn : 196*r ≤ n) :
    Competes C e r P (factor*R) :=
  fun N _ hB => compare hl hw (by omega) (h N) (trichotomy hp hB hr hn N)

lemma tariff_count (C : Circuit signature L 1) (e : BitString n → BitString L)
    (P : Finset (Pins C)) (N X Y Z : ℕ) :
    X * SatBand.clippedCost C e N P ≤ N * retained C e P (tariff X Y Z) := by
  unfold SatBand.clippedCost retained
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mul_comm X]
  exact Nat.mul_le_mul (min_le_left _ _) (by unfold tariff;omega)

lemma tariff_total (C : Circuit signature L 1) (e : BitString n → BitString L)
    (P : Finset (Pins C)) (N X Y Z : ℕ) :
    Z * SatBand.clippedCost C e N P ≤ retained C e P (tariff X Y Z) := by
  unfold SatBand.clippedCost retained
  rw [mul_sum]
  exact sum_le_sum fun _ _ =>
    le_trans (Nat.mul_le_mul_left _ (min_le_right _ _)) (Nat.le_add_left _ _)

lemma tariff_moment (C : Circuit signature L 1) (e : BitString n → BitString L)
    (P : Finset (Pins C)) (hs : N ≤ z^3) (X Y Z : ℕ) :
    Y * SatBand.clippedCost C e N P ≤ z * retained C e P (tariff X Y Z) := by
  unfold SatBand.clippedCost retained
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun w _ => ?_
  refine (Nat.mul_le_mul_left Y (clip_le hs _)).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (by unfold tariff;omega)

lemma moment_cap (ht : retained C e P (joint u l) ≤ 144*n*8^l*(8^l*8^u))
    (hs : N ≤ z^3) :
    SatBand.clippedCost C e N P ≤ z * (144*n) * 2^(u+l) := by
  have hh := tariff_moment C e P hs ((8^l*8^u)^2) (8^l*4^(u+l)) (8^l)
  have he : 8^l*8^u = 4^(u+l)*2^(u+l) := by
    rw [width_power,← mul_pow]
    rfl
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8^l*4^(u+l))
  refine hh.trans ((Nat.mul_le_mul_left z ht).trans_eq ?_)
  rw [he]
  ring

lemma joint_budget (ht : retained C e P (joint u l) ≤ 144*n*8^l*(8^l*8^u)) :
    Budget C e P (8^u) (8^l*8^u) := by
  intro N
  refine ⟨?_,?_,?_⟩
  · have hh := tariff_count C e P N ((8^l*8^u)^2) (8^l*4^(u+l)) (8^l)
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8^l*(8^l*8^u))
    unfold joint at ht
    linarith only [hh,Nat.mul_le_mul_left N ht]
  · rcases eq_zero_or_pos N with rfl|hN
    · simp [SatBand.clippedCost]
    obtain ⟨z,_,hz,hu,_⟩ := cover (k:=3) (r:=1) (by decide) hN (by decide)
    rw [one_mul] at hz hu
    have hh := Nat.pow_le_pow_left (moment_cap ht hz) 3
    have he : (2^(u+l))^3 = (8^l*8^u:ℕ) := by
      rw [← pow_mul,mul_comm (u+l),pow_mul,width_power]
      rfl
    rw [mul_pow,mul_pow,he] at hh
    linarith only [hh,Nat.mul_le_mul_right ((144*n)^3*(8^l*8^u)) hu]
  have hh := tariff_total C e P N ((8^l*8^u)^2) (8^l*4^(u+l)) (8^l)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (8:ℕ)^l)
  exact hh.trans (ht.trans_eq (by ring))

theorem sufficient (hp : Projection e) (ha : ∀ x, e x ∘ a = x)
    (hr : 0 < r) (hs : 0 < s) (hns : 196*s ≤ n) (hn : 196*r*(D+1) ≤ n) (hR : scale n r s D R) :
    ∃ (C : Circuit signature L 1) (P : Finset (Pins C)),
      P.card ≤ D ∧ Within C e r ∧ Competes C e s P (factor*R) := by
  obtain ⟨u,l,H,m,h⟩ := layout hr hs (by omega) hn hR
  obtain ⟨C,P,hP,hC,ht⟩ := h.assemble ha hr
  exact ⟨C,P,hP,hC,(joint_budget ht).competes hp h.budget (by positivity) hs hns⟩



end QGCT.Quantum.SatMoment
