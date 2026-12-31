module

public import QGCT.Gap.TupleSquareCells

/-!
# Sharing a decoder across both halves and all their quarters

Joining two complete libraries costs one AND for every
combined label. A linear-size library in the number of
labels is obtained by appending one address bit at a time.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


variable {V : Table (n+k) k}


namespace Library

variable {r s a b : ℕ}


def Can (k b : ℕ) :=
  ∀ {m : ℕ} {U : Pool m} (u : Fin k → BooleanFunction m),
    (∀ i, u i ∈ U) → Synthesis interpretation U (low u) b

theorem Can.mono (h : Can k a) (hab : a ≤ b) : Can k b :=
  fun u hu => (h u hu).mono Set.Subset.rfl Set.Subset.rfl hab

theorem Can.split (hl : Can r a) (hr : Can s b) : Can (r+s) (a+(b+2^(r+s))) := by
  intro m U u hu
  let l := u ∘ Fin.castAdd s
  let z := u ∘ Fin.natAdd r
  apply (hl l (fun _ => hu _)).trans
  apply (hr z (fun _ => Or.inl (hu _))).trans
  let W := U ∪ low l ∪ low z
  have hh (w) : Synthesis interpretation W {matchWord u w} 1 := by
    have h₁ : matchWord l (w ∘ Fin.castAdd s) ∈ W := Or.inl (Or.inr ⟨_,rfl⟩)
    have h₂ : matchWord z (w ∘ Fin.natAdd r) ∈ W := Or.inr ⟨_,rfl⟩
    have he : matchWord u w = fun x => matchWord l (w ∘ Fin.castAdd s) x &&
        matchWord z (w ∘ Fin.natAdd r) x := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [matchWord,decide_eq_true_eq,Bool.and_eq_true]
      constructor
      · rintro he
        rw [← he]
        exact ⟨rfl,rfl⟩
      rintro ⟨h₁,h₂⟩
      funext i
      cases i using Fin.addCases with
      | left i => exact congrFun h₁ i
      | right i => exact congrFun h₂ i
    rw [he]
    exact (Synthesis.of_mem h₁).and (Synthesis.of_mem h₂)
  simpa [low,W,rows] using Synthesis.family (matchWord u) (fun _ => 1) hh

theorem bit : Can 1 1 :=
  fun u hu => block_library u hu (by decide)

theorem zero : Can 0 1 := by
  intro m U u _
  refine (Synthesis.const true).mono Set.Subset.rfl ?_ le_rfl
  rintro _ ⟨w,rfl⟩
  apply Set.mem_singleton_iff.mpr
  funext x
  exact decide_eq_true (Subsingleton.elim _ _)

theorem linear (k : ℕ) : Can k (3*2^k) := by
  induction k with
  | zero => exact zero.mono (by decide)
  | succ k ih =>
    apply Can.mono (Can.split ih bit)
    rw [pow_succ]
    have : 0 < 2^k := by positivity
    omega

end Library

end Cells

end QGCT.Gap.Tuple