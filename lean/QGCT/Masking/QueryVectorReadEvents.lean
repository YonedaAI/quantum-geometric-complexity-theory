module

public import QGCT.Masking.QueryVectorReadTwice

/-!
# Product bound for simultaneous binary events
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

def event (P : Ω → Prop) (x : Ω) : ℝ := if P x then 1 else 0

theorem avg_event (P : Ω → Prop) [DecidablePred P] :
    avg (event P) = (#{x | P x} : ℝ) / Fintype.card Ω := by
  have he (x) : event P x = if P x then (1 : ℝ) else 0 := by
    by_cases hx : P x <;> simp [event,hx]
  simp [avg,he]

theorem avg_event_square (P : Ω → Prop) [DecidablePred P] :
    avg (fun x => event P x ^ 2) = (#{x | P x} : ℝ) / Fintype.card Ω := by
  rw [← avg_event P]
  have he (x) : event P x ^ 2 = event P x := by by_cases hx : P x <;> simp [event,hx]
  simp only [he]

theorem read_events (A : Finset J) (S : J → Finset I) (P : J → Ω → Prop)
    (D : Ω → Prop) [∀ j, DecidablePred (P j)] [DecidablePred D]
    (hs : ∀ j∈A, ∀ x y, (∀ i∈S j, x i = y i) → P j x → P j y)
    (hh : ∀ i, #{j∈A | i∈S j} ≤ 2)
    (hd : ∀ x, D x → ∀ j∈A, P j x)
    (p : ℝ) (hp : ∀ j∈A, (#{x | P j x} : ℝ) / Fintype.card Ω ≤ p) :
    ((#{x | D x} : ℝ) / Fintype.card Ω)^2 ≤ p^#A := by
  have hn (B : Ω → Prop) (x) : 0 ≤ event B x := by unfold event;split <;> norm_num
  have ht (j) (hj : j∈A) : Localized (S j) (event (P j)) := by
    intro x y he
    have hx : P j x ↔ P j y := ⟨hs j hj x y he,hs j hj y x (fun i hi => (he i hi).symm)⟩
    simp [event,hx]
  have he (x) : event D x ≤ ∏ j∈A, event (P j) x := by
    by_cases hx : D x
    · have hw : ∏ j∈A, event (P j) x = 1 :=
        prod_eq_one fun j hj => by simp [event,hd _ hx j hj]
      rw [hw]
      simp [event,hx]
    rw [event,ite_eq_right hx]
    exact prod_nonneg fun _ _ => hn _ _
  rw [← avg_event]
  apply (pow_le_pow_left₀ (avg_nonneg (hn D)) (avg_mono he) 2).trans
  apply (read_twice A S (fun j => event (P j))
    (fun _ _ => hn _) ht hh univ (fun _ _ => subset_univ _)).trans
  rw [← prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => avg_nonneg fun _ => sq_nonneg _)
    (fun j hj => (avg_event_square _).trans_le (hp j hj))

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
