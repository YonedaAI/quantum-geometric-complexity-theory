module

public import QGCT.Quantum.SatConditionalBinary

/-!
# Transcript information with arbitrary real amplitudes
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
open Real

/-- Weighted information of the record, with masses p(x)². The total
weight can be arbitrary and zero-mass inputs are allowed. -/
def information (p : BitString n → ℝ) (ρ : BitString n → K) (A : Finset (BitString n)) :=
  (energy p A * log (energy p A) -
    ∑ x ∈ A, p x ^ 2 * log (energy p (level ρ A x))) / log 2

lemma information_nonneg (p : BitString n → ℝ) (ρ : BitString n → K)
    (A : Finset (BitString n)) : 0 ≤ information p ρ A := by
  refine div_nonneg (sub_nonneg.mpr ?_) (log_nonneg (by norm_num))
  have he : energy p A * log (energy p A) = ∑ x ∈ A, p x ^ 2 * log (energy p A) :=
    sum_mul _ _ _
  rw [he]
  refine sum_le_sum fun x hx => ?_
  rcases (sq_nonneg (p x)).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  have hs : p x ^ 2 ≤ energy p (level ρ A x) :=
    single_le_sum (s:=level ρ A x) (f:=fun y => p y ^ 2)
      (fun _ _ => sq_nonneg _) (mem_filter.mpr ⟨hx,rfl⟩)
  have hm : energy p (level ρ A x) ≤ energy p A :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (log_le_log (h.trans_le hs) hm) h.le

lemma information_zero (p : BitString n → ℝ)
    (h : ∀ x ∈ A, ∀ y ∈ A, ρ x = ρ y) : information p ρ A = 0 := by
  have he (x) (hx : x ∈ A) : level ρ A x = A :=
    filter_true_of_mem fun y hy => h y hy x hx
  have hs : (∑ x ∈ A, p x ^ 2 * log (energy p (level ρ A x))) =
      ∑ x ∈ A, p x ^ 2 * log (energy p A) := sum_congr rfl fun x hx => by rw [he x hx]
  rw [information,hs,← sum_mul]
  simp [energy]

lemma energy_join (p : BitString n → ℝ) (hd : Disjoint A B) :
    energy p (A ∪ B) = energy p A + energy p B := sum_union hd

lemma information_split (p : BitString n → ℝ) (hd : Disjoint A B)
    (h : ∀ x ∈ A, ∀ y ∈ B, ρ x ≠ ρ y) :
    information p ρ (A ∪ B) = information p ρ A + information p ρ B +
      binary (energy p A) (energy p B) := by
  have hl (x) (hx : x ∈ A) : level ρ (A ∪ B) x = level ρ A x := by
    ext y
    simp only [level,mem_filter,mem_union]
    exact ⟨fun ⟨e,f⟩ => ⟨e.resolve_right fun hy => h x hx y hy f.symm,f⟩,
      fun ⟨e,f⟩ => ⟨.inl e,f⟩⟩
  have hr (x) (hx : x ∈ B) : level ρ (A ∪ B) x = level ρ B x := by
    ext y
    simp only [level,mem_filter,mem_union]
    exact ⟨fun ⟨e,f⟩ => ⟨e.resolve_left fun hy => h y hy x hx f,f⟩,
      fun ⟨e,f⟩ => ⟨.inr e,f⟩⟩
  simp only [information,energy_join _ hd,sum_union hd,binary]
  rw [sum_congr rfl (fun x hx => congrArg
    (fun D => p x ^ 2 * log (energy p D)) (hl x hx)),
    sum_congr rfl (fun x hx => congrArg
      (fun D => p x ^ 2 * log (energy p D)) (hr x hx))]
  ring

@[simp] lemma information_ones (ρ : BitString n → K) (A : Finset (BitString n)) :
    information (fun _ => 1) ρ A = info ρ A := by simp [information,info,energy]

end QGCT.Quantum.SatConditional
