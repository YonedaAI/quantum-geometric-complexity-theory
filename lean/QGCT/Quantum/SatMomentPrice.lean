module

public import QGCT.Quantum.SatBlockTop

/-!
# A capped charge per shared gate above a fixed threshold
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatMoment

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched SatConditional SatTrail SatContrast
open scoped Classical BigOperators

variable {n L d a b i j k m s t M : ℕ} {C : Circuit signature L 1}
    {e : BitString n → BitString L} {P : Finset (Pins C)}
    {R : Finset (Pins C)} {F : BitString n → Finset (Pins C)}

/-- One contribution per actual shared gate, ignoring all globally
cheap gates and capping every other contribution. -/
def fee (a t m : ℕ) := if t < m then min (a*t) (4 * Nat.sqrt m) else 0

lemma fee_le (a t m : ℕ) : fee a t m ≤ a*t := by
  unfold fee
  split
  · exact min_le_left _ _
  exact Nat.zero_le _

lemma fee_root (a t m : ℕ) : fee a t m ≤ 4 * Nat.sqrt m := by
  unfold fee
  split
  · exact min_le_right _ _
  exact Nat.zero_le _

lemma sqrt_nat {c : ℕ} (h : c ≤ m) : Real.sqrt c ≤ 2 * Nat.sqrt m := by
  by_cases hm : m = 0
  · have hc := Nat.eq_zero_of_le_zero (h.trans_eq hm)
    simp [hc,hm]
  have hs : 1 ≤ Nat.sqrt m := Nat.le_sqrt'.mpr (by rw [one_pow]; omega)
  have hu := h.trans (Nat.lt_succ_sqrt' m).le
  have hh : (c:ℝ) ≤ ((Nat.sqrt m:ℝ)+1)^2 := by
    exact_mod_cast hu
  refine (Real.sqrt_le_sqrt hh).trans ?_
  rw [Real.sqrt_sq (by positivity)]
  exact_mod_cast (show Nat.sqrt m+1 ≤ 2*Nat.sqrt m by omega)

lemma local_bound {c : ℕ} {u : ℝ} (hc : t < c) (hg : c ≤ m) (hu : 0 ≤ u) (hv : u ≤ 1) (a : ℕ) :
    SatBand.localPrice (a*t:ℝ) c u ≤ (a*t:ℝ) * fee a t m := by
  rw [fee,ite_eq_left (hc.trans_le hg),Nat.cast_min,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  have ht := SatBand.localPrice_le (by positivity : (0:ℝ) ≤ a * (t:ℝ)) hu c
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine ht.trans (min_le_min ?_ ?_)
  · rw [← sq]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hu hv)
  have hh := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.sqrt_nonneg c) hv)
    (by positivity : (0:ℝ) ≤ 2 * (a * (t:ℝ)))
  linarith only [hh,mul_le_mul_of_nonneg_left (sqrt_nat hg)
    (by positivity : (0:ℝ) ≤ a * (t:ℝ))]

lemma mean_le {g : Pins C → ℝ} {f : Pins C → BitString n → ℝ}
    (hf : Schedule C e R t univ F) (hn : ∀ w, 0 ≤ g w)
    (h : ∀ x, ∀ w ∈ F x, f w x ≤ g w) :
    mean C F f ≤ ∑ w ∈ R, g w := by
  rw [mean,div_le_iff₀ (unit_pos _),mul_comm,energy,sum_mul]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (sum_le_sum (h x)).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hn _))
  exact fun w hw => ((hf x (mem_univ _) w).mp hw).1

lemma bill (hf : Schedule C e R t univ F) (hp : Projection e) (a : ℕ) :
    SatBand.ledger C e (ones n) univ F (a*t) / energy (ones n) univ ≤
      (a*t:ℝ) * ∑ w ∈ R, (fee a t (least C e w univ):ℝ) := by
  rw [mul_sum]
  refine mean_le hf (fun _ => by positivity) fun x w hw => ?_
  have hs := ((hf x (mem_univ _) w).mp hw).2
  exact local_bound hs (least_mono hp _ (subset_univ _)) uncertainty_nonneg uncertainty_le a

theorem dual (hp : Projection e) (hd : (d:ℝ) ≤ drift (response C e))
    (a : ℕ) (ht : 1 ≤ t) :
    2*a*d ≤ 2*C.size+1 + a*(a*t + ∑ w ∈ signals C, fee a t (least C e w univ)) := by
  obtain ⟨F,hf⟩ := schedule_exists C e (signals C) t univ
  have hh := (SatBand.dual (by positivity : 0 ≤ (a*t:ℝ)) hf hp ht hd).trans
    (add_le_add_right (bill hf hp a) _)
  have hv : (cap C e univ t:ℝ) ≤ (2*C.size+1:ℝ)*t := by
    exact_mod_cast cap_bound C e univ ht
  have hu := hf.average_shared hp ht
  have hx : 2*(a:ℝ)*d ≤ 2*C.size+1 +
      a*(a*(t:ℝ) + ∑ w ∈ signals C, (fee a t (least C e w univ):ℝ)) := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ht : 0 < (t:ℝ))
    linarith only [hh,hu,hv,mul_nonneg (depth_nonneg (C:=C) (F:=F)) (Nat.cast_nonneg t)]
  exact_mod_cast hx

lemma discard {f : Pins C → ℕ} (h : ∀ w, f w ≤ k) (P : Finset (Pins C)) :
    (∑ w ∈ signals C, f w) ≤ P.card * k + ∑ w ∈ signals C \ P, f w := by
  have hs : signals C ⊆ P ∪ (signals C \ P) := by
    intro w hw
    by_cases hx : w ∈ P
    · exact mem_union_left _ hx
    exact mem_union_right _ (mem_sdiff.mpr ⟨hw,hx⟩)
  have hd : Disjoint P (signals C \ P) :=
    disjoint_left.mpr fun _ hw he => (mem_sdiff.mp he).2 hw
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)).trans ?_
  rw [sum_union hd]
  have hu := sum_le_sum (s:=P) fun w _ => h w
  rw [sum_const,smul_eq_mul] at hu
  exact Nat.add_le_add_right hu _

lemma positive (hs : 2*C.size+1 ≤ a*d) : 0 < a := by
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,zero_mul] at hs
  omega

theorem single (hp : Projection e) (hd : (d:ℝ) ≤ drift (response C e))
    (hs : 2*C.size+1 ≤ a*d) (ht : 1 ≤ t) (P : Finset (Pins C)) :
    d ≤ (P.card+1)*(a*t) + ∑ w ∈ signals C \ P, fee a t (least C e w univ) := by
  have hx := discard (C:=C) (fun w => fee_le a t (least C e w univ)) P
  have hu := dual hp hd a ht
  apply Nat.le_of_mul_le_mul_left _ (positive hs)
  linarith only [hs,hu,Nat.mul_le_mul_left a hx]



end QGCT.Quantum.SatMoment
