module

public import QGCT.Gap.IsolationPareto

/-!
# Removing constant signals before comparing gate costs

For an arbitrary simultaneous computation, all nonconstant
outputs can be retained without paying for any constant.
This lets binary and NOT counts serve as the two resources.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

theorem flat_id {x : Wire n} : Flat id x ↔ Static x :=
  ⟨fun h => ⟨x (ground n),funext h⟩,fun h => static_flat h id⟩

theorem prune (p : Program signature n k) :
    ∃ m, ∃ q : Program signature n m,
      (∀ x ∈ available interpretation p, ¬ Static x → x ∈ available interpretation q) ∧
      q.cost bcost ≤ p.cost bcost ∧ q.cost notCost ≤ p.cost notCost ∧
      q.cost bcost + q.cost notCost = m := by
  induction p with
  | empty =>
    exact ⟨0,.empty,fun _ hx _ => hx,le_rfl,le_rfl,rfl⟩
  | gate p l ih =>
    obtain ⟨m,q,hq,hb,ht,hc⟩ := ih
    let v := fun i => p.wireFunction interpretation (l.wires i)
    have hv (i) : ¬ Static (v i) → v i ∈ available interpretation q :=
      hq _ ⟨l.wires i,rfl⟩
    have hh : ∀ x ∈ available interpretation (p.gate l),
        x = applyGate l.op v ∨ x ∈ available interpretation p :=
      fun _ hx => Set.mem_insert_iff.mp (available_step p l hx)
    rw [Program.cost_gate,Program.cost_gate]
    by_cases hs : Static (applyGate l.op v) ∨ ∃ i, Static (v i)
    · refine ⟨_,q,?_,hb.trans (Nat.le_add_right _ _),ht.trans (Nat.le_add_right _ _),hc⟩
      intro x hx hn
      rcases hh x hx with rfl|hx
      · obtain ⟨i,hi⟩ := hs.resolve_left hn
        have hd : ∃ j, Flat id (v j) := ⟨i,flat_id.mpr hi⟩
        obtain ⟨j,hj⟩ := (simplify (o:=l.op) hd).resolve_left (fun h => hn (flat_id.mp h))
        have he : applyGate l.op v = v j := hj
        rw [he] at hn ⊢
        exact hv j hn
      exact hq _ hx hn
    have ho : ¬ Static (applyGate l.op v) := fun h => hs (Or.inl h)
    have ha (i) := hv i (fun h => hs (Or.inr ⟨i,h⟩))
    obtain ⟨t,hu,hv',he⟩ := Slices.Full.append q l.op v ha
    refine ⟨_,t,?_,?_,?_,?_⟩
    · intro x hx hn
      exact (hh x hx).elim (fun h => h.symm ▸ hv') (fun h => hu (hq x h hn))
    · rw [he]; omega
    · rw [he]; omega
    rw [he,he]
    have := nonstatic_binary ho
    omega

theorem recover_counts (hg : ¬ Static g) {p : Program signature (r+7*m) k}
    (hp : chain g m ∈ available interpretation p) :
    ∃ j, ∃ q : Program signature r j, g ∈ available interpretation q ∧
      q.cost bcost + 11*m ≤ p.cost bcost ∧
      q.cost bcost + q.cost notCost + 11*m ≤ p.cost bcost + p.cost notCost + 1 := by
  obtain ⟨u,t,ht,hb,hn,hc⟩ := prune p
  obtain ⟨j,q,hq,hj,hq'⟩ := recover_program hg (ht _ hp (chain_nonstatic hg m))
  have hh := q.cost_binaryCost_add_notCost.le.trans q.cost_nonconstantCost_le
  exact ⟨_,q,hq,hq'.trans hb,by omega⟩

theorem recover_minimal (hg : ¬ Static g) {p : Program signature (r+7*m) k}
    (hp : chain g m ∈ available interpretation p) (hb : p.cost bcost = binarySize (chain g m)) :
    ∃ j, ∃ q : Program signature r j, g ∈ available interpretation q ∧
      q.cost bcost = binarySize g ∧ q.cost notCost ≤ p.cost notCost + 1 := by
  obtain ⟨j,q,hq,hc,hd⟩ := recover_counts hg hp
  rw [chain_exact hg] at hb
  have := binary_le hq
  exact ⟨_,q,hq,by omega,by omega⟩

end QGCT.Gap.PairTests.Isolation
