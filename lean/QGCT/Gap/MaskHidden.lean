module

public import QGCT.Gap.MaskQueries

/-!
# Hard completions with pairwise disjoint disagreement sets

Expose the old table only at a selected address. Its old
circuit cost survives by restriction, and at most two shared
constants suffice for the submodular pullback.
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

open Slices.Lift

variable {e d : ℕ} {b : BitString e}

def hide (f : Wire n) (b : BitString e) : Wire (n+e) :=
  fun x => if rear x = b then f (front x) else true

def select (n : ℕ) (b : BitString e) (x : BitString n) := Fin.append x b

@[simp] theorem selected (f : Wire n) (b : BitString e) : hide f b ∘ select n b = f := by
  funext x
  simp [hide,select]

theorem select_minor (n : ℕ) (b : BitString e) : Minor (select n b) := by
  intro i
  induction i using Fin.addCases with
  | left i => exact Or.inr ⟨i,by funext x; simp [select,source]⟩
  | right i => exact Or.inl (by intro x; simp [select,source])

theorem hide_live (hf : ¬ Static f) (b : BitString e) : ¬ Flat (select n b) (hide f b) := by
  intro h
  apply hf
  refine ⟨f (ground n),funext fun x => ?_⟩
  simpa [hide,select] using h x

theorem hide_nonstatic (hf : ¬ Static f) (b : BitString e) : ¬ Static (hide f b) :=
  fun h => hide_live hf b (static_flat h _)

theorem hide_cost (hf : ¬ Static f) (b : BitString e) :
    poolCost {f} ≤ poolCost {hide f b} := by
  obtain ⟨p,hp⟩ := poolCost_spec ({hide f b} : Pool _)
  obtain ⟨_,q,hq,hj,_⟩ := restrict (select_minor n b) p
  have he := hq _ (hp (Set.mem_singleton _)) (Or.inl (hide_live hf b))
  rw [selected] at he
  exact (poolCost_le q (Set.singleton_subset_iff.mpr he)).trans (by omega)

theorem select_coordinates (n : ℕ) (b : BitString e) :
    Voting.coordinates (select n b) ⊆ inputs n ∪ constants n := by
  rintro _ ⟨i,rfl⟩
  induction i using Fin.addCases with
  | left i => exact Or.inl ⟨i,by funext x; simp [select]⟩
  | right i => exact Or.inr ⟨b i,by funext x; simp [select]⟩

theorem hide_price (f : Wire n) (b : BitString e) :
    maximumPrice {f} ≤ maximumPrice {hide f b} + 2 := by
  have h := Voting.maximum_singleton (select n b) (hide f b)
  rw [selected] at h
  have h₁ := (price_relative (select_coordinates n b)).trans (Voting.maximum_cost _)
  have h₂ : (poolCost (constants n):ℝ) ≤ 2 := by exact_mod_cast constants_cost n
  linarith only [h,h₁,h₂]

def challenge (f : Wire n) (b : BitString e) (m d : ℕ) :=
  hard (hide f b) m (d+1)

def address (n e m d : ℕ) (x : BitString (n+e+7*m+(d+1))) : BitString e :=
  rear (projectOld (n+e) m (d+1) x)

theorem outside (f : Wire n) {x : BitString (n+e+7*m+(d+1))}
    (h : address n e m d x ≠ b) :
    challenge f b m d x = easy (n+e) m (d+1) x :=
  agrees (ite_eq_right h)

theorem challenge_profile (f : Wire n) (b : BitString e) (m d : ℕ) :
    Profiled d (challenge f b m d) (easy (n+e) m (d+1)) :=
  fun _ hs => maskParity_sameSlices _ _ (Nat.lt_succ_of_le hs)

theorem challenge_size (hf : ¬ Static f) (b : BitString e) (m d : ℕ) :
    poolCost {f} + 11*m + 3*(d+1) ≤ poolCost {challenge f b m d} :=
  (Nat.add_le_add_right (Nat.add_le_add_right (hide_cost hf b) _) _).trans
    (hard_cost (hide_nonstatic hf b) m (d+1)).1

theorem challenge_price (f : Wire n) (b : BitString e) (m d : ℕ) :
    maximumPrice {f} ≤ maximumPrice {challenge f b m d} + 3 := by
  unfold challenge
  linarith only [hide_price f b,lower_price (hide f b) m (d+1)]

theorem challenge_saving (hf : ¬ Static f) (b : BitString e) (hm : 10*d+6 ≤ m) :
    4*(d:ℝ)+2 ≤ saving (challenge f b m d) := by
  have h₁ : 10*(d:ℝ)+6 ≤ m := by exact_mod_cast hm
  have h₂ := hard_gap (hide_nonstatic hf b) m (d+1)
  push_cast at h₂
  unfold saving challenge
  linarith only [h₁,h₂,Voting.maximum_cost {hide f b}]

end QGCT.Gap.PairTests.Isolation.Xor
