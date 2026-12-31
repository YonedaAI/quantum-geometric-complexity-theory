module

public import QGCT.Gap.ZonePrice

/-!
# Confinement of exact and approximate optima

The global optimum controls the dual on a smaller state space.
Boundedness suffices to recover a finite rational optimum and a
matching execution with restored reserves.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Zone

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {D : Set (Pool n)} {p q : Pool n → ℚ} {r a : ℚ}

theorem optimal_of_bounded {α : Type*} [Finite α] (R : Rules α) (x y : α) (W : ℝ)
    (hb : ∀ p, Feasible R p → ((p y-p x:ℚ):ℝ) ≤ W) : ∃ p, Optimal R x y p := by
  obtain ⟨C,hc,hu⟩ := Row.reduce R x y
  let D := C.filter fun l => 0 < l.tests
  have hd : D.Nonempty := by
    by_contra he
    obtain ⟨z,hz⟩ := exists_nat_gt W
    obtain ⟨p,hp,hl⟩ := (hu z).mp (fun l hl => by
      have ht : l.tests = 0 := Nat.eq_zero_of_not_pos
        (fun ht => he ⟨l,mem_filter.mpr ⟨hl,ht⟩⟩)
      rw [ht,Nat.cast_zero,zero_mul]
      positivity)
    exact hz.not_ge (le_trans (by exact_mod_cast hl) (hb p hp))
  obtain ⟨l,hl,hm⟩ := D.exists_min_image (fun m => (m.cost:ℚ)/m.tests) hd
  obtain ⟨hl',hk⟩ := mem_filter.mp hl
  have hk' : (0:ℚ) < l.tests := by exact_mod_cast hk
  obtain ⟨p,hp,hq⟩ := (hu ((l.cost:ℚ)/l.tests)).mp (fun m h => by
    rcases Nat.eq_zero_or_pos m.tests with ht|ht
    · rw [ht,Nat.cast_zero,zero_mul]
      positivity
    rw [mul_comm]
    exact (le_div_iff₀ (show (0:ℚ) < m.tests by exact_mod_cast ht)).mp
      (hm m (mem_filter.mpr ⟨h,ht⟩)))
  obtain ⟨h₁,h₂⟩ := hc l hl'
  obtain ⟨Z,hr⟩ := h₁.reserve h₂
  refine ⟨p,hp,Z,l.tests,l.cost,hk,hr,le_antisymm (hr.reserve_bound hp) ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ hk').mp hq

theorem global_bound (h : Admissible q) (hz : q ∅ = 0) (T : Pool n) :
    (q T:ℝ) ≤ maximumPrice T := by
  rw [maximumPrice_eq_rate]
  simpa only [hz,sub_zero] using feasible_rate_le (access n) ((feasible_iff q).mpr h) T

theorem global_nonneg (T : Pool n) : 0 ≤ maximumPrice T := by
  rw [maximumPrice_eq_rate]
  exact le_ciInf fun _ => averageCost_nonneg _ _ _ _

namespace Wall

variable (h : Wall D q r) (ha : 0 < a) (ht : ((a:ℝ)+1)*maximumPrice T < r)

include h

theorem target (ha' : 0 ≤ a) (ht' : ((a:ℝ)+1)*maximumPrice T < r) : T ∈ D := by
  have he := global_bound h.legal h.zero T
  have hm : 0 ≤ (a:ℝ)*maximumPrice T :=
    mul_nonneg (by exact_mod_cast ha') (global_nonneg T)
  apply h.below
  exact_mod_cast (show (q T:ℝ) < r by linarith only [he,hm,ht'])

theorem compare (ha' : 0 ≤ a) (hp : Feasible (moves D) p) (T : Pool n) :
    (mix D q p r a T:ℝ) ≤ ((a:ℝ)+1)*maximumPrice T := by
  have he := feasible_rate_le (access n) (h.extend ha' hp) T
  rw [h.empty_value,zero_div,sub_zero,← maximumPrice_eq_rate,Rat.cast_div,
    Rat.cast_add,Rat.cast_one] at he
  rw [mul_comm]
  apply (div_le_iff₀ _).mp he
  have hh : 0 ≤ (a:ℝ) := by exact_mod_cast ha'
  positivity

include ha ht

theorem upper (hp : Feasible (moves D) p) :
    (q T:ℝ) + (a:ℝ)*((p T-p ∅:ℚ):ℝ) ≤ ((a:ℝ)+1)*maximumPrice T := by
  have he := h.compare ha.le hp T
  rw [mix_in (h.target ha.le ht),Rat.cast_min,Rat.cast_add,Rat.cast_mul] at he
  exact (min_le_iff.mp he).resolve_left ht.not_ge

theorem optimal : ∃ p, Optimal (moves D) ∅ T p := by
  apply optimal_of_bounded _ _ _ ((((a:ℝ)+1)*maximumPrice T-q T)/a)
  intro p hp
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  rw [le_div_iff₀ ha',mul_comm,le_sub_iff_add_le,add_comm]
  exact h.upper ha ht hp

theorem certificate : ∃ (p : Pool n → ℚ) (Z : Multiset (Pool n)) (N c : ℕ),
    Optimal (moves D) ∅ T p ∧ Kept D Z ∧ 0 < N ∧
    Run (moves D) (Z + N • {∅}) (Z + N • {T}) c ∧
    N*maximumPrice T ≤ c ∧
    (N:ℝ)*q T + (a:ℝ)*c ≤ N*((a:ℝ)+1)*maximumPrice T ∧
    (N:ℚ)*(p T-p ∅) = c := by
  obtain ⟨p,hp⟩ := h.optimal ha ht
  obtain ⟨Z,N,c,hn,hr,hc⟩ := hp.certificate
  obtain ⟨Z',hz',hr'⟩ := trim h.empty (h.target ha.le ht) hr
  refine ⟨p,Z',N,c,hp,hz',hn,hr',?_,?_,hc⟩
  · obtain ⟨b,hb,g,hg⟩ := maximumPrice_attained T
    have he := hr'.reserve_bound (p := score g) (fun m hm => score_feasible g hb m (genuine D hm))
    rw [score_empty,sub_zero] at he
    rw [← hg,← score_cast]
    exact_mod_cast he
  have he := mul_le_mul_of_nonneg_left (h.upper ha ht hp.feasible) (Nat.cast_nonneg N)
  have hcr : (N:ℝ)*((p T-p ∅:ℚ):ℝ) = c := by exact_mod_cast hc
  rw [mul_add,mul_left_comm _ (a:ℝ),hcr] at he
  simpa only [mul_assoc] using he

end Wall

end QGCT.Gap.Library.Zone
