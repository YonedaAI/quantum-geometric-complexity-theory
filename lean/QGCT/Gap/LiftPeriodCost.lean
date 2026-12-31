module

public import QGCT.Gap.LiftGraphCost

/-!
# Exponential two-row periods with quadratic unrestricted gate cost

An extra essential input can be introduced with four gates. Hence
the exponential period construction has an inexpensive representative
at every sufficiently large input length, with the same bound even
in lengths between stages of the graph construction.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Lift FourCube Voting

variable {n m a b : ℕ} {f : BooleanFunction n} {g : BooleanFunction m}

theorem Period.transfer (h : Period f a b) (hg : UsesEveryBit g) (u : Mutual f g) :
    Period g a b :=
  ⟨u.selfdual h.dual,hg,u.height.trans h.height,u.ordinary.trans h.ordinary,
    h.positive,h.order,h.reduced,u.rate.trans h.rate,
    fun N => by rw [u.batch,u.rate,h.batches],
    fun j hj => (u.budgets j).trans (h.budgets j hj),ReserveSafe.transfer h.reserve u⟩

theorem shrink_cost (i j : Fin n) :
    poolCost (coordinates (Inflation.shrink i j)) ≤ 4 := by
  let v : BooleanFunction (n+1) := fun x => med (x i.succ) (x j.succ) (x 0)
  have he : v = fun x => (x i.succ && x j.succ) || ((x i.succ || x j.succ) && x 0) := by
    funext x
    unfold v
    cases x i.succ <;> cases x j.succ <;> cases x 0 <;> rfl
  have hi (a : Fin (n+1)) : Synthesis interpretation (inputs (n+1)) {fun x => x a} 0 :=
    Synthesis.of_mem ⟨a,rfl⟩
  have hv : Synthesis interpretation (inputs (n+1)) {v} 4 := by
    rw [he]
    exact ((hi i.succ).and (hi j.succ)).or (((hi i.succ).or (hi j.succ)).and (hi 0))
  have hs : coordinates (Inflation.shrink i j) ⊆ {v} ∪ inputs (n+1) := by
    rintro _ ⟨a,rfl⟩
    by_cases h : a = i
    · exact Or.inl (Set.mem_singleton_iff.mpr (funext fun x => by simp [v,Inflation.shrink,h]))
    exact Or.inr ⟨a.succ,funext fun x => by simp [Inflation.shrink,h]⟩
  have hc := synthesis_cost hv
  rw [cost_free,zero_add] at hc
  exact (cost_mono hs).trans hc

theorem Period.expand_cost (h : Period f a b) (hn : 2 ≤ n) (hm : n ≤ m)
    (hc : poolCost {f} ≤ 5*(n+1)^2+15) :
    ∃ g : BooleanFunction m, Period g a b ∧ poolCost {g} ≤ 5*(m+1)^2+15 := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨f,h,hc⟩
  | succ m hm ih =>
    obtain ⟨g,hg,hc⟩ := ih
    let i : Fin m := ⟨0,by omega⟩
    let j : Fin m := ⟨1,by omega⟩
    have hu := Inflation.mutualLift i j g
    refine ⟨_,hg.transfer (Inflation.essential i j (by simp [i,j]) hg.uses) hu,?_⟩
    have he := batch_singleton (Inflation.shrink i j) g 1
    simp only [batchCost_one] at he
    exact he.trans ((Nat.add_le_add (shrink_cost i j) hc).trans (by nlinarith))

theorem exponential_cost (hn : 9 ≤ n) :
    ∃ (f : BooleanFunction n) (a b : ℕ), 2^((n+3)/24) < a ∧ Period f a b ∧
      poolCost {f} ≤ 5*(n+1)^2 + 15 := by
  let t := Nat.log 2 ((n+3)/12)
  have hl : 2^t ≤ (n+3)/12 := Nat.pow_log_le_self 2 (by omega)
  have hu : (n+3)/12 < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hu
  let s := Myc.stage t
  let := s.finite
  have hh := s.arity
  have := Nat.two_pow_pos t
  obtain ⟨f,hf,hc⟩ := s.period.expand_cost (by omega) (show arity s.V s.V ≤ n by omega)
    s.M.target_cost
  exact ⟨f,s.a,s.b,lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega)) s.large,hf,hc⟩

end QGCT.Gap.Slices.Colors
