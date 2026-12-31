module

public import QGCT.Gap.GuardXorLiteral

/-!
# Tracking the signed outputs and arguments of binary gates

The set of semantic triples undercounts gate occurrences.
This suffices for lower bounds and keeps the later path
arguments independent of program indices.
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

namespace Toggle

open BooleanSemantics
open QGCT.Gap.PairTests.Isolation.Xor (orient)

variable {p : Program signature (r+1) k} {a : BitString r} {w : Wire (r+1)}
  {c : Bool} {x y : Wire r} {ρ : BitString r → BitString n}

namespace Apex

open QGCT.Gap.PairTests.Isolation.Xor (pin)

variable {u v z : Wire (r+1)} {s : BitString r}


structure Node (n : ℕ) where
  out : Wire n
  left : Wire n
  right : Wire n

variable {d e : Node n} {a b : Wire n} {o : Op} {v' : Fin (signature.Arity o) → Wire n}

def Node.reads (d : Node n) (a : Wire n) := a = d.left ∨ a = d.right

def Node.binary (d : Node n) : Prop :=
  d.out = (fun a => d.left a && d.right a) ∨ d.out = (fun a => d.left a || d.right a)

def node (o : Op) (v : Fin (signature.Arity o) → Wire n) : Node n :=
  match o,v with
  | .and,v => ⟨applyGate .and v,v 0,v 1⟩
  | .or,v => ⟨applyGate .or v,v 0,v 1⟩
  | .not,v => ⟨applyGate .not v,v 0,v 0⟩
  | .const c,_ => ⟨fun _ => c,fun _ => c,fun _ => c⟩

def nodes : {k : ℕ} → Program signature n k → Finset (Node n)
  | _, .empty => ∅
  | _, .gate q l =>
    if bcost l.op = 1 then
      insert (node l.op (fun i => q.wireFunction interpretation (l.wires i))) (nodes q)
    else nodes q

theorem nodes_step (q : Program signature n k) (l : Line signature n k) :
    nodes q ⊆ nodes (q.gate l) := by
  rw [nodes]
  split
  · exact subset_insert _ _
  exact Finset.Subset.rfl

theorem binary (h : d ∈ nodes t) : d.binary := by
  induction t with
  | empty => exact (notMem_empty _ h).elim
  | gate q l ih =>
    obtain ⟨o,v⟩ := l
    rw [nodes] at h
    split at h
    · next he =>
      rcases mem_insert.mp h with rfl|h
      · cases o with
        | and => exact Or.inl rfl
        | or => exact Or.inr rfl
        | const c | not => contradiction
      exact ih h
    exact ih h

theorem node_out (v : Fin (signature.Arity o) → Wire n) :
    (node o v).out = applyGate o v := by cases o <;> rfl

def Node.loses (P : Wire n → Prop) (d : Node n) :=
  ¬Static d.out ∧ (P d.out ∨ P d.left ∨ P d.right)

def lost (P : Wire n → Prop) (q : Program signature n k) :=
  (nodes q).filter (Node.loses P)

theorem loses (hd : d ∈ nodes t) (hn : ¬Static d.out) (hr : d.reads a)
    {P : Wire n → Prop} (ha : P a) : d ∈ lost P t := by
  refine mem_filter.mpr ⟨hd,hn,Or.inr ?_⟩
  rcases hr with rfl|rfl
  · exact Or.inl ha
  exact Or.inr ha

theorem lost_step {P : Wire n → Prop} {σ : BitString r → BitString n}
    (l : Line signature n k) (h : ∀ u ∈ available interpretation (t.gate l), P u → Flat σ u) :
    (lost P (t.gate l)).card ≤ (lost P t).card +
      credit σ l.op (fun i => t.wireFunction interpretation (l.wires i)) := by
  unfold lost
  rw [nodes]
  split
  · next he =>
    rw [filter_insert]
    split
    · next hd =>
      let v := fun i => t.wireFunction interpretation (l.wires i)
      have hc : credit σ l.op v = 1 := by
        apply ite_eq_left
        refine ⟨⟨he,?_⟩,?_⟩
        · rcases hd.2 with hl|hl
          · apply Or.inl
            rw [node_out] at hl
            exact h _ ⟨.gate (Fin.last _),by rw [Program.wireFunction_gate,Program.gateFunction_gate_last]; rfl⟩ hl
          apply Or.inr
          obtain ⟨o,q⟩ := l
          cases o with
          | const c | not => contradiction
          | and | or =>
            rcases hl with hl|hr
            · exact ⟨0,h _ (Constants.prior _ _ ⟨q 0,rfl⟩) hl⟩
            exact ⟨1,h _ (Constants.prior _ _ ⟨q 1,rfl⟩) hr⟩
        simpa only [node_out] using hd.1
      rw [show credit σ l.op (fun i => t.wireFunction interpretation (l.wires i)) = 1 from hc]
      exact card_insert_le _ _
    exact Nat.le_add_right _ _
  exact Nat.le_add_right _ _

theorem project_lost (h : Minor ρ) (q : Program signature n k)
    (P : Wire n → Prop) (hp : ∀ u ∈ available interpretation q, P u → Flat ρ u) :
    ∃ j, ∃ Q : Program signature r j, (∀ u ∈ available interpretation q, Carry ρ Q u) ∧
      j + (lost P q).card ≤ k := by
  induction q with
  | empty =>
    refine ⟨0,.empty,?_,le_rfl⟩
    rintro _ ⟨w,rfl⟩
    cases w with
    | input i =>
      change Carry ρ _ (source i)
      intro hh
      obtain ⟨j,hj⟩ := (h i).resolve_left (hh.resolve_right (primary_varies i))
      exact ⟨.input j,hj.symm⟩
    | gate i => exact Fin.elim0 i
  | gate p l ih =>
    have hh := fun u hu => hp u (Constants.prior p l hu)
    obtain ⟨m,Q,hQ,hb⟩ := ih hh
    let v := fun i => p.wireFunction interpretation (l.wires i)
    obtain ⟨j,W,hW,ha,hm,_⟩ := carry_step Q l.op v (fun i => hQ _ ⟨l.wires i,rfl⟩)
    have hr : (lost P (p.gate l)).card ≤ (lost P p).card + credit ρ l.op v := lost_step l hp
    refine ⟨j,W,?_,by omega⟩
    intro x hx
    rcases Set.mem_insert_iff.mp (available_step p l hx) with rfl|hp
    · exact ha
    exact fun he => hW (hQ _ hp he)

end Apex


end Toggle

end QGCT.Gap.PairTests.Isolation.Guard
