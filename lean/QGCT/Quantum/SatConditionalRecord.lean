module

public import QGCT.Quantum.SatConditionalForecast

/-!
# Weighted information and chronological charging in the shared DAG
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatConditional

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
    {A B U : Finset (BitString n)} {K : Type} {ρ : BitString n → K}
lemma fixed_record (W : BitString n → BitString n → ℝ) (p : BitString n → ℝ)
    (hf : Frozen C e R ∅ A) :
    Balance W p (record C e R) A 0 ∧ information p (record C e R) A = 0 := by
  have hc (x) (hx : x ∈ A) (y) (hy : y ∈ A) : record C e R x = record C e R y := by
    funext w
    obtain ⟨b,hb⟩ := hf _ w.property (notMem_empty _)
    exact (hb x hx).trans (hb y hy).symm
  have he : changed W (record C e R) A = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun y hy => ite_eq_right (not_not.mpr (hc _ hx _ hy))
  exact ⟨by simp [Balance,he],information_zero _ hc⟩

lemma split_gate (hw : Witness W p) (hp : Projection e) (w : Pins C) :
    Certified W p (A.filter fun x => observe C e w x = true)
      (A.filter fun x => observe C e w x = false) (least C e w A) := by
  obtain ⟨F,hF,he⟩ := fits (C:=C) hp w A
  have h (b) (x) (hx : x ∈ A.filter fun x => observe C e w x = b) :
      F.eval interpretation x = b :=
    (he x (mem_filter.mp hx).1).trans (mem_filter.mp hx).2
  exact (certify hw.symmetric hw.leaf F (h true) (h false)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hF)
      (mul_nonneg (energy_nonneg _ _) (energy_nonneg _ _)))

/-- On each fixed public fiber, charge only the best formula for each
selected wire given the earlier values seen on this particular input. -/
theorem Witness.charged (hw : Witness W p) (hp : Projection e)
    {f : Pins C → BitString n → ℝ} (hc : Causal C e R θ f)
    (hs : P ⊆ R) (hf : Frozen C e R P A)
    (hi : ∀ x ∈ A, ∀ y ∈ A, θ x = θ y) :
    changed W (record C e R) A ^ 2 ≤ bill C e R P θ p A * information p (record C e R) A ∧
    information p (record C e R) A ≤ P.card * energy p A ∧
    changed W (record C e R) A ^ 2 ≤ bill C e R P θ p A * loss C e P f p A := by
  induction P using Finset.strongInductionOn generalizing A with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with he | hn
    · subst P
      obtain ⟨h₀,h₁⟩ := fixed_record W p hf
      exact ⟨by simpa [bill,Balance] using h₀,by simp [h₁],by simpa [bill,Balance] using h₀⟩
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
    obtain ⟨hB,hsB,hfB⟩ := ij (A:=B) (hf.freeze v true)
      (fun x hx y hy => hi x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    obtain ⟨hU,hsU,hfU⟩ := ij (A:=U) (hf.freeze v false)
      (fun x hx y hy => hi x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    constructor
    · have hj := join hw.symmetric hd ht bill_nonneg bill_nonneg hB hU (split_gate hw hp v)
      rw [← bill_join hd,he] at hj
      exact hj.trans (mul_le_mul_of_nonneg_right (bill_step hp hv hi hlt) (information_nonneg _ _ _))
    constructor
    · rw [← he,information_split _ hd ht,energy_join _ hd,
        ← card_erase_add_one hv,Nat.cast_add,Nat.cast_one]
      linarith only [hsB,hsU,binary_upper (energy_nonneg p B) (energy_nonneg p U)]
    have hr := residual_step (e:=e) p (hc.fixed (hs hv) hi hlt)
    have hj := join_loss hw.symmetric hd ht bill_nonneg bill_nonneg hfB hfU
      (split_gate hw hp v) hv (by rw [he]; exact hr)
    rw [← bill_join hd,he] at hj
    exact hj.trans (mul_le_mul_of_nonneg_right (bill_step hp hv hi hlt) loss_nonneg)

theorem Witness.record_bound (hw : Witness W p) (hp : Projection e)
    (hs : P ⊆ R) (hf : Frozen C e R P A) :
    Balance W p (record C e R) A (∑ w ∈ P, cost C e R w) ∧
    information p (record C e R) A ≤ P.card * energy p A := by
  obtain ⟨h,h',_⟩ := hw.charged (θ:=fun _ => ()) (f:=fun _ _ => 0) hp
    (fun _ _ _ _ _ => rfl) hs hf (fun _ _ _ _ => rfl)
  exact ⟨h.trans (mul_le_mul_of_nonneg_right (bill_le hp _ _ _ _ _) (information_nonneg _ _ _)),h'⟩

end QGCT.Quantum.SatConditional
