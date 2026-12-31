module

public import QGCT.Gap.GuardConstantLine

/-!
# A transferable remainder of the original program

Split off a program computing the varying signals.
All discarded lines can be replayed with precisely their
original operation counts on a new cube. The replay only
needs at least one input and the original number of active
NOT gates in the preceding computation.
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

namespace Constants

variable {p : Program signature n k} {q : Program signature n m} {i d : ℕ}
  {s : Program signature r i} {u v : Wire n} {c : Bool}


structure Split (p : Program signature n k) (q : Program signature n m) : Prop where
  clean : Clean p q
  full : q.cost bcost + q.cost notCost = m
  price : q.cost notCost ≤ p.cost notCost
  replay : ∀ {r i}, 0 < r → ∀ s : Program signature r i, q.cost notCost ≤ s.cost notCost →
    ∃ j, ∃ t : Program signature r j, available interpretation s ⊆ available interpretation t ∧
      Stores p t ∧ j + m = k + i ∧ ∀ w, t.cost w + q.cost w = p.cost w + s.cost w

theorem split_program (p : Program signature n k) :
    ∃ m, ∃ q : Program signature n m, Split p q := by
  induction p with
  | empty =>
    refine ⟨0,.empty,fun _ h _ => h,rfl,le_rfl,?_⟩
    intro r i hr s _
    refine ⟨i,s,Set.Subset.rfl,?_,by omega,fun w => ?_⟩
    · rintro b ⟨u,hu⟩
      cases u with
      | input j => exact (primary_varies j ⟨b,hu⟩).elim
      | gate j => exact Fin.elim0 j
    simp [Program.cost]
  | gate p l ih =>
    obtain ⟨m,q,hq⟩ := ih
    let v := fun j => p.wireFunction interpretation (l.wires j)
    have hv (j) : ¬Static (v j) → v j ∈ available interpretation q :=
      hq.clean _ ⟨l.wires j,rfl⟩
    have hh : ∀ x ∈ available interpretation (p.gate l),
        x = applyGate l.op v ∨ x ∈ available interpretation p :=
      fun _ hx => Set.mem_insert_iff.mp (available_step p l hx)
    by_cases hs : Static (applyGate l.op v) ∨ ∃ i, Static (v i)
    · refine ⟨m,q,?_,hq.full,hq.price.trans (by rw [Program.cost_gate]; omega),?_⟩
      · intro x hx hn
        rcases hh x hx with rfl|hx
        · obtain ⟨i,hi⟩ := hs.resolve_left hn
          have hd : ∃ j, Flat id (v j) := ⟨i,flat_id.mpr hi⟩
          obtain ⟨j,hj⟩ := (simplify (o:=l.op) hd).resolve_left (fun h => hn (flat_id.mp h))
          have he : applyGate l.op v = v j := hj
          rw [he] at hn ⊢
          exact hv j hn
        exact hq.clean _ hx hn
      intro r i hr s ht
      obtain ⟨j,t,ht',hw,hk,hc⟩ := hq.replay hr s ht
      have he : q.cost notCost ≤ t.cost notCost := by
        have := hc notCost
        have := hq.price
        omega
      obtain ⟨u,hu,hu',hb⟩ := replay hr l hq.clean hw he
      refine ⟨_,u,ht'.trans hu,hu',by omega,fun w => ?_⟩
      rw [hb,Program.cost_gate]
      have := hc w
      omega
    have ho : ¬ Static (applyGate l.op v) := fun h => hs (Or.inl h)
    have ha (i) := hv i (fun h => hs (Or.inr ⟨i,h⟩))
    obtain ⟨t,hu,hv',he⟩ := Slices.Full.append q l.op v ha
    refine ⟨_,t,?_,?_,?_,?_⟩
    · intro x hx hn
      exact (hh x hx).elim (fun h => h.symm ▸ hv') (fun h => hu (hq.clean x h hn))
    · rw [he,he]
      have := nonstatic_binary ho
      have := hq.full
      omega
    · rw [he,Program.cost_gate]; exact Nat.add_le_add_right hq.price _
    intro r i hr s ht
    rw [he] at ht
    obtain ⟨j,u,hu',hw,hk,hc⟩ := hq.replay hr s (by omega)
    refine ⟨j,u,hu',?_,by omega,fun w => ?_⟩
    · intro c hc
      exact hw c ((hh _ hc).resolve_left (fun h => ho ⟨_,h.symm⟩))
    rw [he,Program.cost_gate]
    have := hc w
    omega

end Constants

end QGCT.Gap.PairTests.Isolation.Guard
