module

public import QGCT.Gap.GuardAddress

/-!
# Charging constant outputs in full truth-table problems

Every distinct constant value appearing in the original
program allows one line for reinstatement. Removing all
constant signals together leaves the other outputs intact.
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


def colors (U : Pool r) : Finset Bool := univ.filter (fun b => (fun _ => b) ∈ U)

theorem mem_colors {b : Bool} : b ∈ colors U ↔ (fun _ => b) ∈ U := by simp [colors]

def varying (U : Pool r) : Pool r := {w | w ∈ U ∧ ¬Static w}

theorem moving (U : Pool r) : Moving (varying U) := fun _ hw => hw.2

theorem reserve (p : Program signature n k) :
    ∃ m, ∃ q : Program signature n m,
      (∀ x ∈ available interpretation p, ¬ Static x → x ∈ available interpretation q) ∧
      q.cost bcost ≤ p.cost bcost ∧ q.cost notCost ≤ p.cost notCost ∧
      m + (colors (available interpretation p)).card ≤ k := by
  induction p with
  | empty =>
    refine ⟨0,.empty,fun _ hx _ => hx,le_rfl,le_rfl,?_⟩
    have hz : colors (available interpretation (.empty : Program signature n 0)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro b hb
      obtain ⟨i,hi⟩ := mem_colors.mp hb
      cases i with
      | input i => exact primary_varies i ⟨b,hi⟩
      | gate i => exact Fin.elim0 i
    rw [hz]
    exact le_rfl
  | gate p l ih =>
    obtain ⟨m,q,hq,hb,ht,hc⟩ := ih
    let v := fun i => p.wireFunction interpretation (l.wires i)
    have hv (i) : ¬ Static (v i) → v i ∈ available interpretation q :=
      hq _ ⟨l.wires i,rfl⟩
    have hh : ∀ x ∈ available interpretation (p.gate l),
        x = applyGate l.op v ∨ x ∈ available interpretation p :=
      fun _ hx => Set.mem_insert_iff.mp (available_step p l hx)
    have hh' : colors (available interpretation (p.gate l)) ⊆
        insert (applyGate l.op v (ground n)) (colors (available interpretation p)) := by
      intro b hb
      rcases hh _ (mem_colors.mp hb) with he|hb
      · exact mem_insert.mpr (Or.inl (congrFun he (ground n)))
      exact mem_insert_of_mem (mem_colors.mpr hb)
    rw [Program.cost_gate,Program.cost_gate]
    by_cases hs : Static (applyGate l.op v) ∨ ∃ i, Static (v i)
    · refine ⟨_,q,?_,hb.trans (Nat.le_add_right _ _),ht.trans (Nat.le_add_right _ _),?_⟩
      · intro x hx hn
        rcases hh x hx with rfl|hx
        · obtain ⟨i,hi⟩ := hs.resolve_left hn
          have hd : ∃ j, Flat id (v j) := ⟨i,flat_id.mpr hi⟩
          obtain ⟨j,hj⟩ := (simplify (o:=l.op) hd).resolve_left (fun h => hn (flat_id.mp h))
          have he : applyGate l.op v = v j := hj
          rw [he] at hn ⊢
          exact hv j hn
        exact hq _ hx hn
      have hc' := (card_le_card hh').trans (card_insert_le _ _)
      omega
    have ho : ¬ Static (applyGate l.op v) := fun h => hs (Or.inl h)
    have ha (i) := hv i (fun h => hs (Or.inr ⟨i,h⟩))
    obtain ⟨t,hu,hv',he⟩ := Slices.Full.append q l.op v ha
    refine ⟨_,t,?_,?_,?_,?_⟩
    · intro x hx hn
      exact (hh x hx).elim (fun h => h.symm ▸ hv') (fun h => hu (hq x h hn))
    · rw [he]; omega
    · rw [he]; omega
    have hr : colors (available interpretation (p.gate l)) ⊆
        colors (available interpretation p) := by
      intro b hb
      exact mem_colors.mpr ((hh _ (mem_colors.mp hb)).resolve_left (fun he => ho ⟨b,he.symm⟩))
    have hc' := card_le_card hr
    omega

theorem append_colors (B : Finset Bool) (p : Program signature r k) :
    ∃ q : Program signature r (k+B.card), available interpretation p ⊆ available interpretation q ∧
      (∀ b ∈ B, (fun _ => b) ∈ available interpretation q) ∧
      q.cost bcost = p.cost bcost ∧ q.cost notCost = p.cost notCost := by
  induction B using Finset.induction_on with
  | empty => exact ⟨p,Set.Subset.rfl,by simp,rfl,rfl⟩
  | @insert b B hb ih =>
    obtain ⟨q,hq,hq',hc⟩ := ih
    obtain ⟨s,hs,hb',hs'⟩ := append_static q b
    rw [card_insert_of_notMem hb,← add_assoc]
    refine ⟨s,hq.trans hs,?_,hs'.1.trans hc.1,hs'.2.trans hc.2⟩
    intro c hc
    rcases mem_insert.mp hc with rfl|hc
    · exact hb'
    exact hs (hq' _ hc)

theorem reinstate {p : Program signature r k}
    (hp : varying U ⊆ available interpretation p) :
    ∃ q : Program signature r (k+(colors U).card), U ⊆ available interpretation q ∧
      q.cost bcost = p.cost bcost ∧ q.cost notCost = p.cost notCost := by
  obtain ⟨q,hq,hs,hc⟩ := append_colors (colors U) p
  refine ⟨q,?_,hc⟩
  intro f hf
  by_cases hh : Static f
  · obtain ⟨b,rfl⟩ := hh
    exact hs _ (mem_colors.mpr hf)
  exact hq (hp ⟨hf,hh⟩)

end QGCT.Gap.PairTests.Isolation.Guard
