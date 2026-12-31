module

public import QGCT.Uniform.Metric
public import CslibFrontier.Computability.Complexity.Classes.SharpP.ApproximateCounting
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
public import CslibFrontier.Computability.Complexity.Classes.PH.Collapse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# All normalized positive counting observables under a collapse

Under P = NP, every [0,1]-valued ratio of two #P functions with
positive denominator can be approximated to each fixed precision by
a finite readout. The only counting input is CSLib's deterministic
approximation theorem. We use no exact counting hypothesis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM

namespace QGCT.Uniform

structure Ratio where
  top : Word → ℕ
  bottom : Word → ℕ
  numerator : top ∈ SharpP encBits
  denominator : bottom ∈ SharpP encBits
  positive : ∀ x, 0 < bottom x
  bounded : ∀ x, top x ≤ bottom x

namespace Ratio

def reading (R : Ratio) : Reading where
  value x := R.top x / (R.bottom x : ℝ)
  lo _ := by positivity
  hi x := (div_le_one (by exact_mod_cast R.positive x)).mpr (by exact_mod_cast R.bounded x)

theorem transfer (h : P encBits = NP encBits) {β : Type} (enc : β ↪ List Bool) :
    NP enc ⊆ P enc :=
  NP_subset_PH.trans (PH_eq_P_of_P_encBits_eq_NP h).le

theorem approximate (h : P encBits = NP encBits) {f : Word → ℕ} (hf : f ∈ SharpP encBits)
    {k : ℕ} (hk : 0 < k) :
    ∃ F, ComputableInPolyTime F encBits encNat ∧
      ∀ x, (f x:ℝ) ≤ F x ∧ (F x:ℝ) ≤ (1+1/(k:ℝ)) * (f x:ℝ) := by
  obtain ⟨F,hF,he⟩ := SharpP.exists_deterministic_approxCount_of_NP_subset_P
    (transfer h) hf (Polynomial.C k) (by simp [hk.ne'])
  refine ⟨F,hF,fun x => ?_⟩
  obtain ⟨h₁,h₂⟩ := he x
  rw [Polynomial.eval_C] at h₂
  refine ⟨by exact_mod_cast h₁,?_⟩
  have hh : (k:ℝ) * F x ≤ (k+1:ℝ) * f x := by exact_mod_cast h₂
  have hkp : 0 < (k:ℝ) := by positivity
  field_simp
  linarith only [hh]

theorem compare_eq (F G : Word → ℕ) (r : ℚ) (hr : 0 ≤ r) :
    {x | (r:ℝ) * G x < (F x:ℝ)} =
    {x | r.num.natAbs * G x < r.den * F x} := by
  ext x
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hn : (r.num.natAbs:ℝ) = r.num := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr)]
  simp only [Set.mem_ofPred_eq]
  rw [Rat.cast_def,div_mul_eq_mul_div,div_lt_iff₀ hd,← hn,mul_comm (F x:ℝ)]
  norm_cast

theorem compare {F G : Word → ℕ} (hf : ComputableInPolyTime F encBits encNat)
    (hg : ComputableInPolyTime G encBits encNat) (r : ℚ) (hr : 0 ≤ r) :
    {x | (r:ℝ) * G x < (F x:ℝ)} ∈ P encBits := by
  rw [compare_eq F G r hr]
  exact ⟨fun x => decide (r.num.natAbs * G x < r.den * F x),by polytime,fun _ => by simp⟩

variable (R : Ratio)

theorem cut (h : P encBits = NP encBits) (p q : ℚ) (hpq : 0 < (q:ℝ)-p) :
    Cuts encBits {x | (q:ℝ) < R.reading.value x} {x | (p:ℝ) < R.reading.value x}ᶜ := by
  by_cases hp : (p:ℝ) < 0
  · refine ⟨∅ᶜ,compl_mem_P empty_mem_P,fun _ _ => by simp,Set.disjoint_left.mpr ?_⟩
    exact fun x hx _ => hx (hp.trans_le (R.reading.lo x))
  by_cases hq : 1 ≤ (q:ℝ)
  · exact ⟨∅,empty_mem_P,fun x hx => False.elim ((R.reading.hi x).not_gt (hq.trans_lt hx)),
      Set.disjoint_empty _⟩
  let r := (p+q)/2
  have hr : (r:ℝ) = ((p:ℝ)+q)/2 := by simp [r]
  have hr₀ : 0 ≤ (r:ℝ) := by linarith
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < ((q:ℝ)-p)/2 by linarith)
  let k := n+1
  let e := 1/(k:ℝ)
  have he : e < ((q:ℝ)-p)/2 := by simpa [e,k] using hn
  have he₀ : 0 ≤ e := by unfold e; positivity
  obtain ⟨F,hF,hf⟩ := approximate h R.numerator (Nat.succ_pos n)
  obtain ⟨G,hG,hg⟩ := approximate h R.denominator (Nat.succ_pos n)
  refine ⟨_,compare hF hG r (by exact_mod_cast hr₀),?_,Set.disjoint_left.mpr ?_⟩
  · intro x hx
    have hb : (0:ℝ) < R.bottom x := by exact_mod_cast R.positive x
    have hl : (q:ℝ) * R.bottom x < R.top x := (lt_div_iff₀ hb).mp hx
    calc
      (r:ℝ) * G x ≤ (r:ℝ) * ((1+e) * R.bottom x) := mul_le_mul_of_nonneg_left (hg x).2 hr₀
      _ < (q:ℝ) * R.bottom x := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right (by nlinarith) hb
      _ < _ := hl.trans_le (hf x).1
  intro x hx hy
  have hb : (0:ℝ) < R.bottom x := by exact_mod_cast R.positive x
  have hl : (R.top x:ℝ) ≤ (p:ℝ) * R.bottom x := (div_le_iff₀ hb).mp (le_of_not_gt hx)
  apply (show (r:ℝ) * G x < F x from hy).not_ge
  calc
    (F x:ℝ) ≤ (1+e) * R.top x := (hf x).2
    _ ≤ (1+e) * ((p:ℝ) * R.bottom x) := mul_le_mul_of_nonneg_left hl (by linarith)
    _ ≤ (r:ℝ) * R.bottom x := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hb.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (hg x).1 hr₀

theorem vanishing (h : P encBits = NP encBits) (U : Universal) :
    essential (R.reading.commutator U.pair) = 0 := by
  refine le_antisymm (le_of_forall_gt fun a ha => ?_) (essential_nonneg _)
  obtain ⟨b,hb⟩ := (countable_P encBits).exists_eq_range ⟨_,empty_mem_P⟩
  obtain ⟨n,hn⟩ := R.reading.finite_of_cuts b hb (R.cut h) (half_pos ha)
  exact (R.reading.essential_of_oscillation U b (fun i => hb.symm ▸ Set.mem_range_self i) hn).trans_lt
    (half_lt_self ha)

end Ratio
end QGCT.Uniform
