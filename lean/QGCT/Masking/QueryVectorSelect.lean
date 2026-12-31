module

public import QGCT.Masking.QueryVectorTransfer

/-!
# Selecting a worst priced output from an arbitrary pool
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

abbrev Sequences (w : ℕ → ℕ) := ∀ n, BitString n → BitString (w n)
abbrev Pick (w : ℕ → ℕ) := ∀ n, Option (Fin (w n))

/-- The dummy wire allows the output arity to vanish on arbitrary widths. -/
def line (F : BitString n → BitString j) : Option (Fin j) → BooleanFunction n
  | none => Noise.emptyTable n
  | some i => wire F i

theorem Mode.line_le (π : Mode) (F : BitString n → BitString j) (i : Option (Fin j)) :
    π.scalar (line F i) ≤ π.cost (coordinates F) + 1 := by
  cases i with
  | some i =>
    exact (π.single (show line F (some i) ∈ coordinates F from ⟨i,rfl⟩)).trans
      (Nat.le_succ _)
  | none =>
    apply le_trans _ (Nat.le_add_left ..)
    cases π with
    | gates =>
      rw [congrFun Mode.gates_scalar n]
      exact zero_size n
    | prices =>
      apply Nat.ceil_le.mpr
      exact (maximum_complexity _).trans (Nat.cast_le.mpr (zero_size n))

theorem Mode.worst (π : Mode) (F : BitString n → BitString j) :
    ∃ i : Option (Fin j), π.cost (coordinates F) ≤
      (coordinates F).ncard * π.scalar (line F i) := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => π.scalar (line F i)) univ_nonempty
  refine ⟨i,π.upper _ _ ?_⟩
  rintro _ ⟨k,rfl⟩
  exact hi (some k) (mem_univ _)

variable {A W : ℕ → ℕ}

def Mode.Small (π : Mode) (A : ℕ → ℕ) (F : Sequences W) :=
  Fits A (fun n => π.cost (coordinates (F n)))

theorem Mode.from_lines (π : Mode) (hA : Base A) (F G : Sequences W)
    (hc : ∀ᶠ n in atTop, (coordinates (F n)).ncard ≤ (coordinates (G n)).ncard*2)
    (hw : ∀ i : Pick W, Fits A (fun n => π.scalar (line (G n) (i n))) →
      Fits A (fun n => π.scalar (line (F n) (i n)))) (hg : π.Small A G) : π.Small A F := by
  choose i hi using fun n => π.worst (F n)
  have hj := hw i ((hA.sum hg (hA.poly (show PolynomiallyBounded (fun _ => 1) by fun_prop))).weaken
    (Eventually.of_forall fun n => π.line_le (G n) (i n)))
  have hh := (hA.sum (hA.poly (show PolynomiallyBounded id by fun_prop)) hg).mult
    (hA.poly (show PolynomiallyBounded (fun _ => 2) by fun_prop))
  apply (hh.mult hj).weaken
  filter_upwards [hc] with n hn
  exact (hi n).trans (Nat.mul_le_mul_right _ (hn.trans
    (Nat.mul_le_mul_right _ (π.count (coordinates (G n))))))

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
