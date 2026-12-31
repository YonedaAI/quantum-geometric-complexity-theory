module

public import QGCT.Gap.TourRounds

/-!
# Finite-size Hamiltonicity bound from block exposure

For every k ≥ 2 and q ≥ 0 with k(6q+4) ≤ m there is a finite
integral coverage certificate. Its normalized value is bounded
below by the displayed closed expression.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Tour

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

variable {M : Mask m} {q d : ℕ} {J : Finset (Fin k)} {r : ℝ}

theorem sum_index (n : ℕ) : (∑ i ∈ range n, (i:ℝ)) = n*((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem sum_cutoff (q : ℕ) :
    (∑ d ∈ range (3*q), cutoff q d) = 12*(q:ℝ)^2+q := by
  rw [show 3*q = 2*q+q by omega,sum_range_add]
  have h₁ : (∑ d ∈ range (2*q), cutoff q d) =
      ∑ d ∈ range (2*q), (6*(q:ℝ)-d) := by
    exact sum_congr rfl fun d hd => ite_eq_left (mem_range.mp hd)
  have h₂ : (∑ d ∈ range q, cutoff q (2*q+d)) =
      ∑ d ∈ range q, (4*(q:ℝ)-2-4*d) := by
    apply sum_congr rfl
    intro i _
    rw [cutoff,ite_eq_right (by omega)]
    push_cast
    ring
  rw [h₁,h₂,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,← mul_sum,
    sum_index,sum_index,card_range,card_range,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  ring

def coefficient (q : ℕ) : ℝ :=
  48*(q:ℝ)^2 + 46*q + 16 - 3*q*Real.sqrt (6*q)/2

theorem coefficient_eq (q : ℕ) :
    (3*(q:ℝ)+4)^2+2*(∑ d ∈ range (3*q), bonus q d) = coefficient q := by
  unfold bonus coefficient
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← sum_div,sum_cutoff,sum_index,
    sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  ring

def lower (k q : ℕ) : ℝ := k*((k:ℝ)-1) * coefficient q - 1

theorem target_zero (k q : ℕ) : target k q 0 = lower k q := by
  simp [target,coefficient_eq,lower]

theorem coloring_at {b : ℕ} (hk : 2 ≤ k) (hm : k*b ≤ m) :
    ∃ C : Fin m → Fin k, ∀ g, b ≤ (part C univ g).card := by
  obtain ⟨F⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k × Fin b) ≤ Fintype.card (Fin m) by simpa)
  let C : Fin m → Fin k := Function.extend F Prod.fst (fun _ => ⟨0,by omega⟩)
  refine ⟨C,fun g => ?_⟩
  let f : Fin b → Fin m := fun i => F (g,i)
  have hin : Function.Injective f := fun _ _ h => (Prod.mk.inj (F.injective h)).2
  have h : Set.MapsTo f (univ : Finset (Fin b)) (part C univ g) := by
    intro i _
    exact mem_part.mpr ⟨mem_univ _,F.injective.extend_apply _ _ (g,i)⟩
  simpa using card_le_card_of_injOn _ h hin.injOn

theorem coloring (hk : 2 ≤ k) (hm : k*width q ≤ m) :
    ∃ C : Fin m → Fin k, Wide C q := coloring_at hk hm

theorem credit (hk : 2 ≤ k) (hm : k*width q ≤ m) :
    Credit (directedHamiltonian m) (lower k q) := by
  obtain ⟨C,h⟩ := coloring hk hm
  rw [← target_zero]
  exact (h.initial hk).credit

theorem price (hk : 2 ≤ k) (hm : k*width q ≤ m) :
    lower k q ≤ maximumPrice {directedHamiltonian m} :=
  (credit hk hm).price

theorem reserve (hk : 2 ≤ k) (hm : k*width q ≤ m) (R N : ℕ) :
    N*lower k q ≤ (reserveCost {directedHamiltonian m} R N:ℝ) :=
  (credit hk hm).reserve R N

end QGCT.Gap.Slices.Cut.Tour
