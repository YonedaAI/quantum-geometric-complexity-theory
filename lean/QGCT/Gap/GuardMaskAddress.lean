module

public import QGCT.Gap.GuardMaskRelative

/-!
# A one-row rejection test with at most one gate per input

Combine all required one bits before inverting. Positive
mismatches need no NOT. Every coordinate is essential,
so the support term in the masked lower bound covers
the whole ordinary cost of this test.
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



def miss (a : BitString n) : Wire n := fun s => decide (s ≠ a)

theorem miss_support (a : BitString n) : (Support.support (miss a)).card = n := by
  have h : Support.support (miss a) = univ := by
    apply eq_univ_of_forall
    intro i
    rw [Support.mem_support]
    have he : Function.update a i (!(a i)) ≠ a := by
      intro he
      simpa using congrFun he i
    exact ⟨a,by simp [miss,he]⟩
  rw [h,card_univ,Fintype.card_fin]

def collect (b : Bool) (s : Finset (Fin n)) : Wire n := fun x =>
  if b then decide (∃ i ∈ s, x i = true) else decide (∀ i ∈ s, x i = true)

theorem merge (b : Bool) (u v : Wire n) :
    poolCost {if b then joinBit u v else meetBit u v} ≤ poolCost {u} + poolCost {v} + 1 := by
  obtain ⟨p,hp⟩ := poolCost_spec (({u} : Pool n) ∪ {v})
  have hl := hp (Or.inl (Set.mem_singleton _))
  have hr := hp (Or.inr (Set.mem_singleton _))
  refine le_trans ?_ (Nat.add_le_add_right (Voting.union_cost _ _) 1)
  cases b
  · obtain ⟨q,_,hq,_⟩ := meet_wire p hl hr
    exact poolCost_le q (Set.singleton_subset_iff.mpr hq)
  obtain ⟨q,_,hq,_⟩ := join_wire p hl hr
  exact poolCost_le q (Set.singleton_subset_iff.mpr hq)

theorem negation (u : Wire n) : poolCost {Bool.not ∘ u} ≤ poolCost {u} + 1 := by
  obtain ⟨p,hp⟩ := poolCost_spec ({u} : Pool n)
  obtain ⟨q,_,hq,_⟩ := Slices.Full.append p .not (fun _ => u) (fun _ => hp (Set.mem_singleton _))
  exact poolCost_le q (Set.singleton_subset_iff.mpr hq)

theorem collect_cost (b : Bool) {s : Finset (Fin n)} (hs : s.Nonempty) :
    poolCost {collect b s} + 1 ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi]
    by_cases h : s.Nonempty
    · have he : collect b (insert i s) =
          if b then joinBit (source i) (collect b s) else meetBit (source i) (collect b s) := by
        funext x
        cases b
        · change decide (∀ j ∈ insert i s, x j = true) = (x i && collect false s x)
          simp [collect]
        change decide (∃ j ∈ insert i s, x j = true) = (x i || collect true s x)
        simp [collect]
      rw [he]
      have hh := merge b (source i) (collect b s)
      rw [Xor.source_cost] at hh
      have := ih h
      omega
    rw [not_nonempty_iff_eq_empty.mp h]
    have he : collect b ({i} : Finset (Fin n)) = source i := by
      funext x
      cases b <;> simp [collect,source]
    rw [insert_empty_eq,he,Xor.source_cost,card_empty]

def positions (a : BitString n) (b : Bool) := univ.filter (fun i => a i = b)

theorem decompose (a : BitString n) :
    miss a = joinBit (collect true (positions a false)) (Bool.not ∘ collect false (positions a true)) := by
  funext s
  change decide (s ≠ a) = (collect true (positions a false) s || !(collect false (positions a true) s))
  apply Bool.eq_iff_iff.mpr
  simp [collect,positions,Function.ne_iff]
  constructor
  · rintro ⟨i,hi⟩
    cases h : a i
    · exact Or.inl ⟨i,h,Bool.eq_true_of_not_eq_false (h ▸ hi)⟩
    exact Or.inr ⟨i,h,Bool.eq_false_of_not_eq_true (h ▸ hi)⟩
  rintro (⟨i,hi,hj⟩|⟨i,hi,hj⟩) <;> exact ⟨i,by simp [hi,hj]⟩

theorem miss_cost (hn : 0 < n) (a : BitString n) : poolCost {miss a} ≤ n := by
  let T := positions a true
  let Z := positions a false
  have hc : T.card + Z.card = n := by
    simpa [T,Z,positions] using card_filter_add_card_filter_not (s:=univ) (fun i => a i = true)
  have he := decompose a
  by_cases ht : T.Nonempty
  · have hu := collect_cost false ht
    have hv := negation (collect false T)
    by_cases hz : Z.Nonempty
    · have hx := collect_cost true hz
      have hh : poolCost {miss a} ≤ poolCost {collect true Z} + poolCost {Bool.not ∘ collect false T} + 1 := by
        rw [he]
        exact merge true _ _
      omega
    have hh : miss a = Bool.not ∘ collect false T := by
      rw [he]
      change joinBit (collect true Z) _ = _
      rw [not_nonempty_iff_eq_empty.mp hz]
      funext s
      simp [joinBit,collect,T]
    rw [hh]
    omega
  have hz : Z.Nonempty := card_pos.mp (by
    have : T.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ht)
    omega)
  have hh : miss a = collect true Z := by
    rw [he]
    change joinBit _ (Bool.not ∘ collect false T) = _
    rw [not_nonempty_iff_eq_empty.mp ht]
    funext s
    simp [joinBit,collect,Z]
  rw [hh]
  have := collect_cost true hz
  omega

end Scatter


end QGCT.Gap.PairTests.Isolation.Guard
