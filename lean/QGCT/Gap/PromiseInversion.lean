module

public import QGCT.Gap.PromiseRank

/-!
# Exact minimum NOT count on the sparse masked table

The old cube embeds among the zero-mask rows. A
prescribed row above its top attains the final value
of the disjunction. Activating all fresh mask bits
there suffices for the full chain-decrease bound.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Promise

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Xor
open BooleanSemantics
variable {S : Finset (BitString n)} {x : BitString n} {F : Wire (n+7*m+r)}
  {p : Program signature (n+7*m+r) k} {α β : ℝ}
local notation "oneWire" => Cslib.Circuits.single

theorem top_chain (f : Wire n) (m : ℕ) : chain f (m+1) ⊤ = true := by
  rw [chain,joined,show left (next (n+7*m)) ⊤ = ⊤ from rfl,
    show seven ⊤ = true by decide]
  rfl

theorem anchor (f : Wire n) (m : ℕ) :
    ∃ s ∈ testSet f m, includeOld n m ⊤ ≤ s ∧ chain f m s = chain f m ⊤ := by
  cases m with
  | zero => exact ⟨_,include_test f 0 ⊤,le_rfl,rfl⟩
  | succ m =>
    rw [top_chain]
    cases h : f ⊤ with
    | true => exact ⟨_,include_test f _ ⊤,le_rfl,by rw [chain_include,h]⟩
    | false =>
      let e := next (n+7*m)
      let a := includeOld n m ⊤
      have hh : chain f m a = false := (chain_include f m _).trans h
      have hu : activity f m a = 0 := (chain_iff _ _ _).mp hh
      refine ⟨install e ⊤ a,mem_filter.mpr ⟨mem_univ _,?_⟩,?_,?_⟩
      · rw [activity]
        change (seven (left e _)).toNat + activity f m (right e _) ≤ 1
        rw [left_install,right_install,hu,add_zero]
        exact Bool.toNat_le _
      · intro i
        obtain ⟨j,rfl⟩ := e.surjective i
        change install e (ground 7) a (e j) ≤ install e ⊤ a (e j)
        cases j <;> simp
      change joined e (chain f m) (install e ⊤ a) = true
      rw [joined_eq,show seven ⊤ = true by decide]
      rfl

theorem sparse_decrease (hF : ∀ x ∈ sparseSet f m r, F x = hard f m r x) :
    decrease (oneWire (hard f m r)) ≤ decrease (oneWire F) := by
  let u := includeAll n m r
  let R := decreaseTo (oneWire F)
  have hr := isDescentRank_decreaseTo (oneWire F)
  have hm : Monotone u := (zero_mono _ _).comp (old_mono _ _)
  have he (x) : F (u x) = f x := by
    rw [hF _ (by simp [sparseSet,u,includeAll,include_test])]
    exact congrFun (hard_include f m r) x
  obtain ⟨s,hs,ha,hc⟩ := anchor f m
  have hu : decrease (oneWire f) ≤ R (zeroPrefix s r) :=
    (bound_at hm he).trans (hr.monotone (zero_mono _ _ ha))
  have hb (y) (hy : Xor.suffix (n+7*m) r y = s) :
      F y = maskParity (chain f m) r y :=
    hF _ (by simpa [sparseSet,hy] using hs)
  have hk := (rank_anchor r hr hb).trans (decreaseTo_le_decrease (oneWire F) _)
  rw [hc] at hk
  rw [hard,mask_decrease,chain_decrease]
  exact (Nat.add_le_add_right hu _).trans hk

theorem sparse_minimum (hF : ∀ x ∈ sparseSet f m r, F x = hard f m r x) :
    minimumNot (hard f m r) ≤ minimumNot F :=
  Nat.clog_mono_right 2 (Nat.add_le_add_right (sparse_decrease hF) 1)

theorem hard_minimum (f : Wire n) (m r : ℕ) :
    minimumNot (hard f (m+1) r) = Nat.clog 2 (decrease (oneWire f) + (r+1)/2 + 1) := by
  rw [hard,mask_minimum,chain_decrease,top_chain]
  rfl

theorem sparse_total (hf : ¬ Static f) (hF : ∀ x ∈ sparseSet f m r, F x = hard f m r x) :
    max (poolCost {f} + 11*m + 3*r)
      (binarySize f + 11*m + 3*r + minimumNot (hard f m r)) ≤ poolCost {F} := by
  apply max_le (sparse_pool hf hF)
  rw [← (hard_cost hf m r).2.2]
  exact (Nat.add_le_add (sparse_binary hf hF) (sparse_minimum hF)).trans (split_lower F)

end QGCT.Gap.PairTests.Isolation.Promise
