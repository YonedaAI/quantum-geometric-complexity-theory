module

public import QGCT.Gap.ChainPrice
public import QGCT.Voting.Substitution

/-!
# Submodular certificates for Markov inversion complexity

Use Samuel Schlesinger's CSLib Frontier formalization of Markov's
classical theorem for shared multi-output circuits. See
CslibFrontier.Computability.Circuit.Boolean.Inversion.Markov,
A. A. Markov, JACM 5(4), 1958, 331–334, doi 10.1145/320941.320945,
and S. Jukna, Boolean Function Complexity, §10.2.

Here a single two-row-invariant submodular valuation whose budget is
at most n+1 certifies every integer NOT threshold of a given target
system. Its normalized ceiling equals the inversion complexity.
Ordinary two-row prices can charge separately for two constants.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open QGCT.Voting

variable {n m b : ℕ} {S : Pool n} {p : SubmodPrice n b}

def monotonePool (n : ℕ) : Pool n := {f | Monotone f}

def InversionPrice (p : SubmodPrice n b) : Prop :=
  ProfileInvariant 2 p.value ∧ p.value (monotonePool n) = 0

def inversions (S : Pool n) := Nat.clog 2 (decrease (panel S) + 1)

theorem inversion_rank (S : Pool n) :
    Monotone (decreaseTo (panel S)) ∧
    (∀ x, decreaseTo (panel S) x < 2^inversions S) ∧
    (∀ f ∈ S, ∀ x y, x ≤ y → decreaseTo (panel S) x = decreaseTo (panel S) y →
      f x = true → f y = true) := by
  have hh := isDescentRank_decreaseTo (panel S)
  refine ⟨fun _ _ he => hh.monotone he,fun x => ?_,?_⟩
  · exact (decreaseTo_le_decrease _ x).trans_lt
      (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _))
  intro f hf x y hxy he
  exact panel_le.mp (hh.preserves_eq hxy he) f hf

theorem InversionPrice.bound (h : InversionPrice p) (S : Pool n) :
    p.value S ≤ inversions S * b := by
  have hs : inputs n ⊆ monotonePool n := by
    rintro _ ⟨i,rfl⟩
    exact fun _ _ he => he i
  have hc : HasConstants (monotonePool n) := fun _ => fun _ _ _ => le_rfl
  obtain ⟨hr,hk,ht⟩ := inversion_rank S
  simpa only [h.2,zero_add] using
    two_row_relative (submod_budget p) h.1 hs hc _ hr hk ht

theorem chainPrice_isInversion {xs : List (BitString n)} (h : xs.IsChain (· ≤ ·)) :
    InversionPrice (chainPrice h) := by
  refine ⟨chainPrice_invariant h,?_⟩
  change charge _ (drops xs (monotonePool n)) = 0
  rw [drops_free h (fun _ hf => hf),charge_zero]

theorem inversion_certificate (S : Pool n) :
    ∃ q : SubmodPrice n (chainBudget n), InversionPrice q ∧
      ⌈score q S⌉₊ = inversions S ∧
      ∀ k, q.value S ≤ k * chainBudget n ↔ inversions S ≤ k := by
  obtain ⟨xs,_,hu,he⟩ := exists_strict_chain_decrease (panel S)
  have hx : xs.IsChain (· ≤ ·) := hu.imp fun _ _ h => h.le
  have hh : drops xs S = decrease (panel S) := he
  refine ⟨chainPrice hx,chainPrice_isInversion hx,?_,fun k => ?_⟩
  · unfold inversions
    rw [← hh]
    exact charge_ceil (drops_lt hx S)
  change charge (chainBits n) (drops xs S) ≤ k * 2^chainBits n ↔ _
  rw [charge_le_iff (drops_lt hx S),inversions,← hh,Nat.clog_le_iff_le_pow (by decide)]
  exact Iff.rfl

theorem two_row_comparison (S : Pool n) :
    inversions S ≤ profileCost 2 S ∧ profileCost 2 S ≤ inversions S + 2 := by
  constructor
  · obtain ⟨p,hp,_,he⟩ := inversion_certificate S
    exact (he _).mp (profile_greatest (submod_budget p) hp.1 _)
  obtain ⟨hr,hk,ht⟩ := inversion_rank S
  exact (two_row_upper (price_budget (profilePrice n 2)) (profileCost_invariant n 2) _
    hr hk ht).trans (Nat.mul_one _).le

theorem panel_coordinates (F : BitString n → BitString m) (x y : BitString n) :
    panel (coordinates F) x ≤ panel (coordinates F) y ↔ F x ≤ F y := by
  rw [panel_le]
  constructor
  · intro h i
    exact Bool.le_iff_imp.mpr (h _ ⟨i,rfl⟩)
  rintro h _ ⟨i,rfl⟩
  exact Bool.le_iff_imp.mp (h i)

theorem decrease_coordinates (F : BitString n → BitString m) :
    decrease (panel (coordinates F)) = decrease F := by
  have hh (xs : List (BitString n)) :
      chainDecrease (panel (coordinates F)) xs = chainDecrease F xs := by
    induction xs with
    | nil => simp [chainDecrease]
    | cons x xs ih =>
      cases xs with
      | nil => simp [chainDecrease]
      | cons y ys =>
        by_cases hu : F x ≤ F y <;> simp only [chainDecrease,panel_coordinates,ih,hu,
          ite_true,ite_false]
  have he : decrease (panel (coordinates F)) = decrease F := by
    apply le_antisymm
    · obtain ⟨xs,_,hx,hu⟩ := exists_strict_chain_decrease (panel (coordinates F))
      rw [← hu,hh]
      exact chainDecrease_le_decrease _ (hx.imp fun _ _ h => h.le)
    obtain ⟨xs,_,hx,hu⟩ := exists_strict_chain_decrease F
    rw [← hu,← hh]
    exact chainDecrease_le_decrease _ (hx.imp fun _ _ h => h.le)
  exact he

theorem inversion_coordinates (F : BitString n → BitString m) :
    inversions (coordinates F) = Nat.clog 2 (decrease F + 1) := by
  rw [inversions,decrease_coordinates]

theorem markov_certificate (F : BitString n → BitString m) :
    ∃ q : SubmodPrice n (chainBudget n), InversionPrice q ∧
      ecomplexityFrom interpretation notCost F id = (⌈score q (coordinates F)⌉₊ : ℕ∞) ∧
      ∀ k : ℕ, (∃ c : Circuit signature n m, c.Computes interpretation F ∧
        c.program.cost notCost ≤ k) ↔ q.value (coordinates F) ≤ k * chainBudget n := by
  obtain ⟨q,hq,hs,hk⟩ := inversion_certificate (coordinates F)
  refine ⟨q,hq,?_,fun k => ?_⟩
  · rw [hs,inversion_coordinates,ecomplexityFrom_notCost_eq_clog]
  rw [exists_computes_notCost_le_iff,hk,inversion_coordinates,Nat.clog_le_iff_le_pow (by decide)]
  exact Iff.rfl

theorem markov_iff_submodular (F : BitString n → BitString m) (k : ℕ) :
    (∃ c : Circuit signature n m, c.Computes interpretation F ∧ c.program.cost notCost ≤ k) ↔
      ∀ b : ℕ, ∀ p : SubmodPrice n b, InversionPrice p → p.value (coordinates F) ≤ k*b := by
  constructor
  · intro h b p hp
    have he : inversions (coordinates F) ≤ k := by
      rw [inversion_coordinates,Nat.clog_le_iff_le_pow (by decide)]
      exact (exists_computes_notCost_le_iff F k).mp h
    exact (hp.bound _).trans (Nat.mul_le_mul_right _ he)
  intro h
  obtain ⟨p,hp,_,he⟩ := markov_certificate F
  exact (he k).mpr (h _ p hp)

theorem markov_profile (F : BitString n → BitString m) :
    Nat.clog 2 (decrease F+1) ≤ profileCost 2 (coordinates F) ∧
      profileCost 2 (coordinates F) ≤ Nat.clog 2 (decrease F+1) + 2 := by
  rw [← inversion_coordinates]
  exact two_row_comparison _

end QGCT.Gap.Slices
