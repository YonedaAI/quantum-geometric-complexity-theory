module

public import QGCT.Gap.MaskTransfer

/-!
# Adaptive lower bounds with unlimited access to small-slice profiles

Queries to any side observation invariant under separate
relabelings of the named slices are free. Count only distinct
truth-table entries read along the execution on the easy table.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Xor

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open BooleanSemantics

variable {f : Wire n} {U : Pool n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

variable {d : ℕ} {α : Type}

def Profiled (d : ℕ) (f g : Wire n) :=
  ∀ S : Finset (Fin n), S.card ≤ d → SameSlices S f g

inductive Observer (n d : ℕ) (α : Type) : Type 1 where
  | result : α → Observer n d α
  | query : BitString n → (Bool → Observer n d α) → Observer n d α
  | profile (A : Type) (read : Wire n → A)
      (honest : ∀ f g, Profiled d f g → read f = read g)
      (next : A → Observer n d α) : Observer n d α

namespace Observer

def run : Observer n d α → Wire n → α
  | .result a, _ => a
  | .query x next, f => (next (f x)).run f
  | .profile _ read _ next, f => (next (read f)).run f

def trace : Observer n d α → Wire n → Finset (BitString n)
  | .result _, _ => ∅
  | .query x next, f => insert x ((next (f x)).trace f)
  | .profile _ read _ next, f => (next (read f)).trace f

theorem same (O : Observer n d α) {g : Wire n} (hs : Profiled d g f)
    (he : ∀ x ∈ O.trace f, g x = f x) : O.run g = O.run f := by
  induction O with
  | result a => rfl
  | query x next ih =>
    rw [trace] at he
    rw [run,run,he x (mem_insert_self _ _)]
    exact ih _ (fun y hy => he _ (mem_insert_of_mem hy))
  | profile _ read honest next ih =>
    rw [run,run,honest _ _ hs]
    exact ih _ he

end Observer

theorem adaptive (hn : 9 ≤ n) (O : Observer (arity n m d) d α)
    (hs : (O.trace (reference n m d)).card+2 ≤ 2^n) :
    ∃ h, Witness n m d h ∧ O.run h = O.run (reference n m d) := by
  obtain ⟨h,hh,he⟩ := completion hn m d _ hs
  exact ⟨h,hh,O.same hh.slices he⟩

theorem distinguish (hn : 9 ≤ n) (O : Observer (arity n m d) d α)
    (separate : ∀ h, Witness n m d h → O.run h ≠ O.run (reference n m d)) :
    2^n - 1 ≤ (O.trace (reference n m d)).card := by
  by_contra! hs
  obtain ⟨h,hh,he⟩ := adaptive hn O (by omega)
  exact separate h hh he

theorem exact_complexity_queries (hn : 9 ≤ n) (O : Observer (arity n m d) d ℕ)
    (hd : d ≤ threshold n+11*m+2)
    (correct : ∀ f, O.run f = complexity interpretation (Cslib.Circuits.single f)) :
    2^n - 1 ≤ (O.trace (reference n m d)).card := by
  apply distinguish hn O
  intro h hh
  rw [correct,correct,← Slices.Lift.cost_single,← Slices.Lift.cost_single]
  have := hh.size
  have := (cheap n m d).1
  omega

theorem exact_price_queries (hn : 9 ≤ n) (O : Observer (arity n m d) d ℝ)
    (hd : 16*d+8 < Balance.width (n+1))
    (correct : ∀ f, O.run f = maximumPrice {f}) :
    2^n - 1 ≤ (O.trace (reference n m d)).card := by
  apply distinguish hn O
  intro h hh
  rw [correct,correct]
  have hu := Voting.maximum_cost {reference n m d}
  have he : (poolCost {reference n m d}:ℝ) ≤ 4*d+1 := by exact_mod_cast (cheap n m d).1
  have hl : 16*(d:ℝ)+8 < Balance.width (n+1) := by exact_mod_cast hd
  linarith only [hl,he,hu,hh.price]

theorem maximum_nonnegative (f : Wire n) : 0 ≤ maximumPrice {f} := by
  obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained {f}
  rw [← hp]
  positivity

def saving (f : Wire n) := (poolCost {f}:ℝ) - maximumPrice {f}

theorem easy_saving (n m d : ℕ) : saving (reference n m d) ≤ 4*d+1 := by
  have h : (poolCost {reference n m d}:ℝ) ≤ 4*d+1 := by exact_mod_cast (cheap n m d).1
  exact (sub_le_self _ (maximum_nonnegative _)).trans h

theorem hard_saving {h : Wire (arity n m d)} (hh : Witness n m d h) (hm : 10*d+6 ≤ m) :
    4*(d:ℝ)+2 ≤ saving h := by
  have h₁ : 10*(d:ℝ)+6 ≤ m := by exact_mod_cast hm
  have h₂ := hh.gap
  push_cast at h₂
  unfold saving
  linarith only [h₁,h₂]

theorem gap_queries (hn : 9 ≤ n) (O : Observer (arity n m d) d Bool)
    (hm : 10*d+6 ≤ m)
    (low : ∀ f, saving f ≤ 4*d+1 → O.run f = false)
    (high : ∀ f, 4*(d:ℝ)+2 ≤ saving f → O.run f = true) :
    2^n - 1 ≤ (O.trace (reference n m d)).card := by
  apply distinguish hn O
  intro h hh
  rw [low _ (easy_saving n m d),high _ (hard_saving hh hm)]
  decide

end QGCT.Gap.PairTests.Isolation.Xor
