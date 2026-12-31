module

public import QGCT.Gap.GuardMaskGap

/-!
# Adaptive queries with arbitrary named-slice observations

Every explicit query on the reference can expose at most
one exceptional address. Queries within the whole class of
free observations remain unlimited. The same lower bound
holds for expected query counts over finite random tapes.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Scatter

open BooleanSemantics Slices
open Slices.Lift (front rear)

variable {h : Wire n} {u : Wire (n+r)} {d N : ℕ}



open QGCT.Gap.PairTests.Isolation.Xor (Observer expected yes)
variable {α Ω : Type} [Fintype Ω]

abbrev size (n m d : ℕ) := n+7*m+(d+1)

theorem balanced (a : BitString n) (m d : ℕ) :
    IsBalancedTable (trial a m d) ∧ IsBalancedTable (reference n m d) ∧
      Xor.Profiled d (trial a m d) (reference n m d) :=
  ⟨maskParity_balanced _ _,maskParity_balanced _ _,
    fun _ hs => maskParity_sameSlices _ _ (Nat.lt_succ_of_le hs)⟩

theorem outside {a : BitString n} {s : BitString (size n m d)}
    (h : Xor.projectOld n m (d+1) s ≠ a) : trial a m d s = reference n m d s :=
  Xor.agrees (by simp [miss,h])

theorem noticed (O : Observer (size n m d) d α) :
    #{a : BitString n | O.run (trial a m d) ≠ O.run (reference n m d)} ≤
      (O.trace (reference n m d)).card := by
  let T := O.trace (reference n m d)
  apply le_trans _ (card_image_le (s:=T) (f:=Xor.projectOld n m (d+1)))
  apply card_le_card
  intro b hb
  by_contra hn
  apply (mem_filter.mp hb).2
  apply O.same (balanced b m d).2.2
  exact fun x hx => outside (fun he => hn (mem_image.mpr ⟨x,hx,he⟩))

theorem deterministic (O : Observer (size n m d) d α)
    (hs : ∀ a : BitString n, O.run (trial a m d) ≠ O.run (reference n m d)) :
    2^n ≤ (O.trace (reference n m d)).card := by
  simpa [hs,BitString] using noticed O

theorem randomized (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    (O : Ω → Observer (size n m d) d α) {δ : ℝ}
    (hs : ∀ a : BitString n, δ ≤ ∑ i,
      if (O i).run (trial a m d) ≠ (O i).run (reference n m d) then w i else 0) :
    (2:ℝ)^n * δ ≤ expected w O (reference n m d) := by
  have h := sum_le_sum (s:=univ) (fun a _ => hs a)
  rw [sum_const,nsmul_eq_mul,card_univ,show Fintype.card (BitString n) = 2^n by simp [BitString],
    sum_comm] at h
  push_cast at h
  apply h.trans
  apply sum_le_sum
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast noticed (O i)) (hw i)

theorem test_lower (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    (O : Ω → Observer (size n m d) d Bool) {δ : ℝ}
    (low : yes w O (reference n m d) ≤ δ)
    (high : ∀ a : BitString n, 1-δ ≤ yes w O (trial a m d)) :
    (2:ℝ)^n * (1-2*δ) ≤ expected w O (reference n m d) := by
  apply randomized w hw O
  intro a
  rw [show 1-2*δ = (1-δ)-δ by ring]
  apply (sub_le_sub (high a) low).trans
  unfold Xor.yes
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  cases (O i).run (trial a m d) <;> cases (O i).run (reference n m d) <;> simp
  linarith only [hw i]

def error (w : Ω → ℝ) (O : Ω → Observer k d ℝ) (S : Wire k → ℝ) (ε : ℝ) (f : Wire k) :=
  ∑ i, if ε < |(O i).run f - S f| then w i else 0

theorem estimate (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (O : Ω → Observer (size n m d) d ℝ) (S : Wire (size n m d) → ℝ) {ε δ : ℝ}
    (sep : ∀ a : BitString n, S (reference n m d) + 2*ε < S (trial a m d))
    (low : error w O S ε (reference n m d) ≤ δ)
    (high : ∀ a : BitString n, error w O S ε (trial a m d) ≤ δ) :
    (2:ℝ)^n * (1-2*δ) ≤ expected w O (reference n m d) := by
  apply randomized w hw O
  intro a
  apply le_trans (b:=1 - (error w O S ε (trial a m d) + error w O S ε (reference n m d)))
    (by linarith only [high a,low])
  unfold error
  rw [← hw',← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  by_cases he : (O i).run (trial a m d) = (O i).run (reference n m d)
  · rw [ite_eq_right (not_not_intro he),he]
    have hh : ε < |(O i).run (reference n m d) - S (trial a m d)| ∨
        ε < |(O i).run (reference n m d) - S (reference n m d)| := by
      by_contra! hn
      linarith only [sep a,(abs_le.mp hn.1).1,(abs_le.mp hn.2).2]
    rcases hh with h|h
    · rw [ite_eq_left h]
      split <;> linarith only [hw i]
    rw [ite_eq_left h]
    split <;> linarith only [hw i]
  rw [ite_eq_left he]
  split <;> split <;> linarith only [hw i]

end Scatter


end QGCT.Gap.PairTests.Isolation.Guard
