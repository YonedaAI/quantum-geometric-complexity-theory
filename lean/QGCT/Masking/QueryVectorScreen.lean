module

public import QGCT.Masking.QueryVectorSurvey

/-!
# A comparison with just two even orders on each wire and two range tests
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

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A W : ℕ → ℕ} {u a : ℝ}

variable {D : ℕ → ℕ}

structure Screen (k : ℕ) (v b : ℝ) (D : ℕ → ℕ)
    (F G : BitString n → BitString j) : Prop where
  left : Survey k v b F G
  right : Survey k v b G F
  individual : ∀ i, two k v b D n (wire F i) (wire G i)

def Mode.Screened (π : Mode) (A W : ℕ → ℕ) (α : ℝ) (k : ℕ) (v b : ℝ) (D : ℕ → ℕ) :=
  ∀ F G : Sequences W, (∀ᶠ n in atTop, Promised (width α n) (G n) ∧
    Screen k v b D (F n) (G n)) → (π.Small A F ↔ π.Small A G)

theorem Comparison.screen (h : Comparison k (v^n) (1/b^n) y δ F G)
    (hv : 0<v) (hd : 2*D n ≤ n+1) (hx : (4:ℝ)*(n+1)≤v^n) : Screen k v b D F G := by
  refine ⟨h.survey hv,h.symm.survey hv,fun i => ⟨?_,?_⟩⟩
  · by_cases hk : 4≤k
    · simp only [shortCopies,shortTolerance,ite_eq_left hk]
      intro xs
      rw [discrepancy,h.synchronous.wire i _ hk xs,sub_self,abs_zero,zero_div]
    simp only [shortCopies,shortTolerance,ite_eq_right hk]
    intro xs
    rw [discrepancy]
    apply (h.scalar i).entry
    have hp := peak_cost (V₀:=fun n => v^n) (n:=n) (by positivity) 1
    norm_num at hp ⊢
    linarith only [hp]
  intro xs
  rw [discrepancy]
  apply (h.scalar i).entry
  have hh : 2*(D n:ℝ) ≤ n+1 := by exact_mod_cast hd
  push_cast
  linarith only [hh,hx]

theorem Screen.line (h : Screen k v b D F G) (hb : 0<b) (i : Option (Fin j)) :
    two k v b D n (Parallel.line F i) (Parallel.line G i) := by
  cases i with
  | some i => exact h.individual i
  | none =>
    constructor <;> intro xs <;> simp only [Parallel.line,sub_self,abs_zero]
    · unfold shortTolerance
      split <;> positivity
    positivity

theorem Mode.Screened.retained {π : Mode} (h : π.Screened A W α k v b D)
    (hv : 1<v) (hd : ∀ᶠ n in atTop, 2*D n ≤ n+1) (u a : ℝ) :
    π.Retained A W α k v b u a := by
  intro F G he
  apply h
  filter_upwards [hd,he,Dense.growth (show PolynomiallyBounded (fun n => 4*(n+1)) by fun_prop)
    zero_lt_one hv] with n hn hh hg
  exact ⟨hh.1,Comparison.screen hh.2 (zero_lt_one.trans hv) hn (by simpa using hg)⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
