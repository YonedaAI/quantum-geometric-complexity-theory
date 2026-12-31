module

public import QGCT.Masking.QueryVectorNetworkLaw

/-!
# Counting arbitrary vector payloads against postprocessing tests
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

def SpreadOut (π : BooleanFunction j) (s : ℕ) :=
  ∀ b, #{z | π z = b} ≤ s

theorem compose_count {π : BooleanFunction j} (hπ : SpreadOut π d) (g : BooleanFunction j) :
    #{U : Payload j | π ∘ U = g} ≤ d^(2^j) := by
  let T (x : BitString j) := univ.filter fun z => π z = g x
  have hh : (univ.filter fun U : Payload j => π ∘ U = g) ⊆ Fintype.piFinset T := by
    intro U hU
    exact Fintype.mem_piFinset.mpr fun x =>
      mem_filter.mpr ⟨mem_univ _,congrFun (mem_filter.mp hU).2 x⟩
  apply (card_le_card hh).trans
  rw [Fintype.card_piFinset]
  apply (prod_le_prod (g:=fun _ => d) fun x _ => hπ (g x)).trans
  simp [BitString]

theorem outer_count {π : BooleanFunction j} (hπ : SpreadOut π d)
    (J : Encoder n j) (g : BooleanFunction n) :
    #{U : Payload j | π ∘ J.write U = g} ≤ d^(2^j) := by
  apply le_trans _ (compose_count hπ (g ∘ J.embed))
  apply card_le_card
  intro U hU
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [← (mem_filter.mp hU).2,Function.comp_assoc,J.recover]

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
