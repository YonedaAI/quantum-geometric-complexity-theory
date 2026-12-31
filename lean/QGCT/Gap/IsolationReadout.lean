module

public import QGCT.Gap.IsolationPinning

/-!
# One negation for the entire readout

Collect low wires by OR, high wires by AND. A single
negation of the high aggregate suffices, independently
of the number of wires or the number of restrictions.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Certificate

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z : Wire n}
  {A U V : Finset (Wire n)} {a : BitString n} {p : Program signature n k}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {b : BitString r}
  {W B : Finset (Wire r)} {q : Program signature r m}


local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

def polar (d : Bool) (U : Finset (Wire n)) : Wire n := fun s => alarm U s ^^ d

theorem polar_one {d : Bool} (hx : x (ground n) = d) : polar d {x} = x := by
  funext s
  simp [polar,alarm_one,normalize,hx]

theorem polar_more {d : Bool} (hx : x (ground n) = d) (U : Finset (Wire n)) :
    polar d (insert x U) = entry (if d then Bool.and else Bool.or) x (polar d U) := by
  funext s
  simp only [polar,entry,alarm_more,normalize,hx]
  cases d <;> cases x s <;> cases alarm U s <;> decide

theorem aggregate_paid {d : Bool} (hu : U.Nonempty)
    (h : ∀ u ∈ U, Stock a p u) (hh : ∀ u ∈ U, u (ground n) = d) :
    ∃ m, ∃ q : Program signature n m, available interpretation p ⊆ available interpretation q ∧
      Stock a q (polar d U) ∧ m + 1 ≤ k + U.card ∧
      q.cost bcost + 1 ≤ p.cost bcost + U.card ∧
      m + p.cost bcost ≤ k + q.cost bcost := by
  induction U using Finset.induction_on with
  | empty => exact (not_nonempty_empty hu).elim
  | @insert x U hx ih =>
    rw [card_insert_of_notMem hx]
    have hv := h _ (mem_insert_self x U)
    have hn := hh _ (mem_insert_self x U)
    rcases U.eq_empty_or_nonempty with rfl|hu
    · rw [insert_empty_eq,polar_one hn]
      exact ⟨_,p,Set.Subset.rfl,hv,by simp,by simp⟩
    obtain ⟨m,q,hq,hs,hb,hb',he⟩ := ih hu (fun _ hw => h _ (mem_insert_of_mem hw))
      (fun _ hw => hh _ (mem_insert_of_mem hw))
    rw [polar_more hn]
    have hg : (if d then Bool.and else Bool.or) = Bool.and ∨
        (if d then Bool.and else Bool.or) = Bool.or := by cases d <;> simp
    obtain ⟨q',hq',ht,hc⟩ := Stock.binary hg (hv.mono hq) hs
    exact ⟨_,q',hq.trans hq',ht,by omega,by omega,by omega⟩

theorem aggregate {d : Bool} (hu : U.Nonempty)
    (h : ∀ u ∈ U, Stock a p u) (hh : ∀ u ∈ U, u (ground n) = d) :
    ∃ m, ∃ q : Program signature n m, available interpretation p ⊆ available interpretation q ∧
      Stock a q (polar d U) ∧ m + 1 ≤ k + U.card ∧
      q.cost bcost + 1 ≤ p.cost bcost + U.card := by
  obtain ⟨m,q,hq,hs,hb,hb',_⟩ := aggregate_paid hu h hh
  exact ⟨m,q,hq,hs,hb,hb'⟩

theorem alarm_union (U V : Finset (Wire n)) :
    alarm (U ∪ V) = entry Bool.or (Bool.not ∘ polar true U) (polar false V) := by
  funext s
  have he : DetectorsQuiet (U ∪ V) s ↔ DetectorsQuiet U s ∧ DetectorsQuiet V s := by
    simp [DetectorsQuiet,or_imp,forall_and]
  apply Bool.eq_iff_iff.mpr
  simp [alarm,entry,polar,he]

theorem readout_paid (hu : U.Nonempty) (h : ∀ u ∈ U, Stock a p u) :
    ∃ m, ∃ q : Program signature n m, Stock a q (alarm U) ∧ m ≤ k + U.card ∧
      q.cost bcost + 1 ≤ p.cost bcost + U.card ∧
      m + p.cost bcost ≤ k + q.cost bcost + 1 := by
  let Z := fun u : Wire n => u (ground n) = true
  let H := U.filter Z
  let L := U.filter (fun u => ¬ Z u)
  have hH (u) (hu : u ∈ H) : u (ground n) = true := (mem_filter.mp hu).2
  have hL (u) (hu : u ∈ L) : u (ground n) = false := Bool.eq_false_iff.mpr (mem_filter.mp hu).2
  have hcard : H.card + L.card = U.card := card_filter_add_card_filter_not Z
  have he : H ∪ L = U := filter_union_filter_not_eq Z U
  have hh (u) (hu : u ∈ H) := h _ (mem_filter.mp hu).1
  have hl (u) (hu : u ∈ L) := h _ (mem_filter.mp hu).1
  rcases H.eq_empty_or_nonempty with h₀|hn
  · rw [h₀,empty_union] at he
    obtain ⟨m,q,_,hs,hb,hb',he'⟩ := aggregate_paid hu h (he ▸ hL)
    rw [show polar false U = alarm U by funext s; simp [polar]] at hs
    exact ⟨_,q,hs,by omega,hb',by omega⟩
  obtain ⟨m,q,hq,hs,hb,hb',he'⟩ := aggregate_paid hn hh hH
  obtain ⟨q',hq',hs',hc'⟩ := hs.flip
  rcases L.eq_empty_or_nonempty with h₀|hn'
  · rw [h₀,union_empty] at he
    rw [← he,show alarm H = Bool.not ∘ polar true H by funext s; simp [polar]]
    exact ⟨_,q',hs',hb,by omega,by omega⟩
  obtain ⟨j,t,ht,hv,hc,hj,hj'⟩ := aggregate_paid hn' (fun u hu => (hl u hu).mono (hq.trans hq')) hL
  obtain ⟨t',_,hw,hw'⟩ := Stock.binary (Or.inr rfl) (hs'.mono ht) hv
  rw [← he,alarm_union,he]
  exact ⟨_,t',hw,by omega,by omega,by omega⟩

theorem readout (hu : U.Nonempty) (h : ∀ u ∈ U, Stock a p u) :
    ∃ m, ∃ q : Program signature n m, Stock a q (alarm U) ∧ m ≤ k + U.card ∧
      q.cost bcost + 1 ≤ p.cost bcost + U.card := by
  obtain ⟨m,q,hs,hb,hb',_⟩ := readout_paid hu h
  exact ⟨m,q,hs,hb,hb'⟩

theorem ordinary {c : ℕ} (h : Proves a f c) : poolCost {f ∘ shift a} ≤ c + 1 := by
  obtain ⟨k,p,U,hu,hs,rfl,hb⟩ := h
  obtain ⟨m,q,⟨y,hy,he⟩,hc,_⟩ := readout hu hs
  have hm : alarm U ∘ shift a = y := by funext s; simp [← he,shift_cancel]
  rw [hm]
  exact (poolCost_le q (Set.singleton_subset_iff.mpr hy)).trans (hc.trans hb)

theorem Precise.ordinary {c d : ℕ} (h : Precise a f c d) :
    ∃ k, ∃ p : Program signature n k, f ∘ shift a ∈ available interpretation p ∧
      k ≤ c+1 ∧ p.cost bcost ≤ d := by
  obtain ⟨k,p,U,hu,hs,rfl,hb,hd⟩ := h
  obtain ⟨m,q,⟨y,hy,he⟩,hc,hc'⟩ := readout hu hs
  have hm : alarm U ∘ shift a = y := by funext s; simp [← he,shift_cancel]
  rw [hm]
  exact ⟨_,q,hy,hc.trans hb,by omega⟩

end QGCT.Gap.PairTests.Isolation.Certificate
