module

public import QGCT.Masking.QueryVectorCoordinateMean

/-!
# A finite read-two product bound by repeated Cauchy–Schwarz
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
namespace Fiber

open Real

variable {I J : Type*}

variable [Fintype I] [DecidableEq I]

local notation "Ω" => (I → Bool)

theorem smooth_product (A : Finset J) (S : J → Finset I) (f : J → Ω → ℝ)
    (hf : ∀ j∈A, ∀ x, 0 ≤ f j x) (hs : ∀ j∈A, Localized (S j) (f j))
    (i : I) (hh : #{j∈A | i∈S j} ≤ 2) :
    avg (fun x => ∏ j∈A, f j x) ≤ avg (fun x => ∏ j∈A, smooth i (f j) x) := by
  rw [← avg_mix i]
  apply avg_mono
  intro x
  apply rms_product (fun j => f j (Function.update x i true))
    (fun j => f j (Function.update x i false)) A _
    (fun j hj => hf j hj _) (filter_subset _ _) hh
  intro j hj he
  have hn : i∉S j := fun h => he (mem_filter.mpr ⟨hj,h⟩)
  apply hs j hj
  intro t ht
  have ht' : t≠i := fun h => hn (h ▸ ht)
  simp [ht']

/-- Squared expectation is at most the product of second moments
if each bit is read by at most two factors. -/
theorem read_twice (A : Finset J) (S : J → Finset I) (f : J → Ω → ℝ)
    (hf : ∀ j∈A, ∀ x, 0 ≤ f j x) (hs : ∀ j∈A, Localized (S j) (f j))
    (hh : ∀ i, #{j∈A | i∈S j} ≤ 2) (K : Finset I) (hk : ∀ j∈A, S j ⊆ K) :
    avg (fun x => ∏ j∈A, f j x)^2 ≤ ∏ j∈A, avg (fun x => f j x ^ 2) := by
  induction K using Finset.induction_on generalizing S f with
  | empty =>
    let z : Ω := fun _ => false
    have he (j) (hj : j∈A) (x : Ω) : f j x = f j z := by
      apply hs _ hj
      exact fun i hi => (notMem_empty _ (hk _ hj hi)).elim
    have ht : (fun x => ∏ j∈A, f j x) = (fun _ : Ω => ∏ j∈A, f j z) :=
      funext fun x => prod_congr rfl fun j hj => he j hj x
    rw [ht,avg_const,← prod_pow]
    apply le_of_eq
    apply prod_congr rfl
    intro j hj
    simp_rw [he j hj]
    exact (avg_const _).symm
  | @insert i K hi ih =>
    have he := smooth_product A S f hf hs i (hh i)
    apply (pow_le_pow_left₀ (avg_nonneg fun x => prod_nonneg
      fun j hj => hf j hj x) he 2).trans
    have hd (t) : #{j∈A | t ∈ (S j).erase i} ≤ 2 := by
      apply le_trans _ (hh t)
      apply card_le_card
      intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_erase.mp (mem_filter.mp hj).2).2⟩
    have hu (j) (hj : j∈A) : (S j).erase i ⊆ K := by
      intro a ha
      obtain ⟨hne,hm⟩ := mem_erase.mp ha
      exact (mem_insert.mp (hk j hj hm)).resolve_left hne
    have ht := ih (fun j => (S j).erase i) (fun j => smooth i (f j))
      (fun _ _ _ => rms_nonneg ..) (fun j hj => (hs j hj).smooth i) hd hu
    simpa only [avg_smooth] using ht

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
