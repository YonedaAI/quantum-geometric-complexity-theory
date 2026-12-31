module

public import QGCT.Masking.QueryVectorFreeSites

/-!
# Exponential decay of simultaneous agreement over affordable permutations
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}
open QGCT.Langlands.Arithmetic

namespace Fiber

variable {I : Type*} {N : ℕ}

local notation "R" => (I → BitString n)

def frequency {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] :=
  (#{x | P x} : ℝ) / Fintype.card X

theorem frequency_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (P : X → Prop) (D : Y → Prop) [DecidablePred P] [DecidablePred D]
    (h : ∀ x, P x ↔ D (e x)) : frequency P = frequency D := by
  have hc := Fintype.card_congr (e.subtypeEquiv h)
  rw [Fintype.card_subtype,Fintype.card_subtype] at hc
  rw [frequency,frequency,hc,Fintype.card_congr e]

variable [Fintype I] [DecidableEq I] {J : Type*} [DecidableEq J]

theorem agreement_decay (F G : BitString n → J)
    (ρ : Equiv.Perm R) (A B : I × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k)
    (p : ℝ) (hp : 0≤p) (hu : p≤1)
    (hf : ∀ i, frequency (fun z => F (z i) = G (ρ z i)) ≤ p) :
    frequency (fun z => F ∘ z = G ∘ (ρ z)) ^ 2 ≤ p^(Fintype.card I-k) := by
  let τ := packedPermutation A B ρ
  let P := fun (i : I) (x : BitString N) => F ((pack A).symm x i) =
    G ((pack B).symm (τ x) i)
  let D := fun x : BitString N => F ∘ (pack A).symm x = G ∘ (pack B).symm (τ x)
  have ht : Function.Surjective τ :=
    (pack B).surjective.comp (ρ.surjective.comp (pack A).symm.surjective)
  have hd : frequency (fun z => F ∘ z = G ∘ (ρ z)) = frequency D := by
    apply frequency_equiv (pack A)
    intro z
    simp [D,τ,perm_packed]
  have he (i) : frequency (P i) ≤ p := by
    apply le_trans _ (hf i)
    exact le_of_eq (frequency_equiv (pack A).symm _ _ (by
      intro x
      simp [P,τ,perm_packed]))
  rw [hd]
  apply le_trans _ (pow_le_pow_of_le_one hp hu (free_cost B τ ht q hc))
  apply read_events (free B τ) (deps A B τ) P D _ (deps_count A B τ ht)
    (fun _ hx j _ => congrFun hx j) p (fun j _ => he j)
  intro j hj x y h hx
  obtain ⟨h₁,h₂⟩ := free_agree A B τ hj x y h
  unfold P
  rw [← h₁,← h₂]
  exact hx

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
