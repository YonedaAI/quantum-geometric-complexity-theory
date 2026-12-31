module

public import QGCT.Quantum.SatAdaptiveSplit

/-!
# Chronological recovery on every public cell
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdaptive

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {P : Finset (Pins C)}
    {A B U : Finset (BitString n)} {K : Type}

variable {J : Type} {σ : BitString n → J} {t q b s r : ℕ}

open SatConditional Cslib.Quantum

variable {H : Type} [Fintype H] [DecidableEq H]
    {ρ : BitString n → Matrix H H ℂ} {decoder : Pins C → BitString n → POVM Bool H}
    {lo hi : ℝ}

lemma combine_cell {J : Finset (Pins C) → Finset (BitString n) → ℝ} {f : BitString n → K}
    (hs : ∀ x y, W x y = W y x) (hd : Disjoint B U)
    (ht : ∀ x ∈ B, ∀ y ∈ U, f x ≠ f y)
    {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : ∀ Q A, 0 ≤ J Q A)
    (hx : (δ * changed W f B)^2 ≤ a * J (P.erase w) B)
    (hy : (δ * changed W f U)^2 ≤ b * J (P.erase w) U)
    (hc : Certified W p B U M)
    (hm : let Δ := J P (B ∪ U) - (J (P.erase w) B + J (P.erase w) U)
          0 ≤ Δ ∧ 4 * energy p B * energy p U * δ^2 ≤ energy p (B ∪ U) * Δ) :
    (δ * changed W f (B ∪ U))^2 ≤ (a + b + M * energy p (B ∪ U)) * J P (B ∪ U) := by
  let V := J (P.erase w) B + J (P.erase w) U
  have h₁ := sq_add ha hb (hj _ _) (hj _ _) hx hy
  have h₂ : (δ * (2 * rectangle W B U)) ^ 2 ≤
      M * energy p (B ∪ U) * (J P (B ∪ U) - V) := by
    unfold Certified at hc
    unfold V
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg δ),
      mul_le_mul_of_nonneg_left hm.2 (Nat.cast_nonneg (α:=ℝ) M)]
  have h₃ := sq_add (add_nonneg ha hb)
    (mul_nonneg (Nat.cast_nonneg _) (energy_nonneg _ _))
    (add_nonneg (hj _ _) (hj _ _)) hm.1 h₁ h₂
  rw [changed_join hs hd ht,mul_add,mul_add]
  rwa [add_sub_cancel] at h₃

/-- A single mixed state serves all requests. The noisiest requests
and the hardest formula segments may lie on different inputs. -/
theorem cascade (hw : Witness W p) (hp : Projection e)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hg : lo ≤ hi)
    (hc : Adaptive C e R θ decoder) (hs : P ⊆ R)
    (hf : Frozen C e R P A) (hi₀ : ∀ x ∈ A, ∀ y ∈ A, θ x = θ y) :
    ((hi-lo) * changed W (record C e R) A)^2 ≤
      bill C e R P θ p A * potential C e ρ decoder lo hi p P A := by
  induction P using Finset.strongInductionOn generalizing A with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with he | hn
    · subst P
      have h₀ := (fixed_record W p hf).1
      simp only [Balance,Nat.cast_zero,zero_mul] at h₀
      rw [mul_pow]
      simpa [bill] using mul_le_mul_of_nonneg_left h₀ (sq_nonneg (hi-lo))
    obtain ⟨v,hv,hl⟩ := exists_min_image P Wire.rank hn
    let B := A.filter fun x => observe C e v x = true
    let U := A.filter fun x => observe C e v x = false
    have he : B ∪ U = A := halves _ _
    have hd : Disjoint B U := by
      refine disjoint_left.mpr fun x hx hy => ?_
      exact Bool.false_ne_true ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2)
    have ht (x) (hx : x ∈ B) (y) (hy : y ∈ U) :
        record C e R x ≠ record C e R y := by
      intro eq
      have hxy : observe C e v x = observe C e v y := congrFun eq ⟨v,hs hv⟩
      rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2] at hxy
      contradiction
    have hlt (w) (hw : w ∈ R) (hwv : w.rank < v.rank) :
        ∃ c, ∀ x ∈ A, observe C e w x = c := hf _ hw (fun h => hwv.not_ge (hl _ h))
    have ij (A : Finset (BitString n)) :=
      ih (P.erase v) (erase_ssubset hv) (A:=A) ((erase_subset _ _).trans hs)
    have hB := ij B (hf.freeze v true)
      (fun x hx y hy => hi₀ x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    have hU := ij U (hf.freeze v false)
      (fun x hx y hy => hi₀ x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    have hj := combine_cell (J:=potential C e ρ decoder lo hi p) (P:=P) (w:=v)
      hw.symmetric hd ht bill_nonneg bill_nonneg
      (fun _ _ => potential_nonneg hρ hg) hB hU (split_gate hw hp v)
      (split hρ hg p hv hd (by rw [he]; exact hc.fixed (hs hv) hi₀ hlt)
        (fun x hx => (mem_filter.mp hx).2) (fun x hx => (mem_filter.mp hx).2))
    rw [← bill_join hd,he] at hj
    exact hj.trans (mul_le_mul_of_nonneg_right (bill_step hp hv hi₀ hlt) (potential_nonneg hρ hg))


end QGCT.Quantum.SatAdaptive
