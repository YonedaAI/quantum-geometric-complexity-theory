module

public import QGCT.Gap.GuardXorPulse

/-!
# A signed cut through a shared computation

A change in one direction leaves a designated set of
signals through a binary gate with an argument changing
in the same direction, provided primary inputs and
inverters are accounted for.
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

variable {u v z : Wire (r+1)} {s : BitString r}



variable {d : Node (r+1)} {b : Bool}

theorem present {d : Node n} (h : d ∈ nodes t) : d.out ∈ available interpretation t := by
  induction t with
  | empty => exact (notMem_empty _ h).elim
  | gate q l ih =>
    rw [nodes] at h
    split at h
    · rcases mem_insert.mp h with rfl|h
      · rw [node_out]
        exact ⟨.gate (Fin.last _),by rw [Program.wireFunction_gate,Program.gateFunction_gate_last]; rfl⟩
      exact Constants.prior _ _ (ih h)
    exact Constants.prior _ _ (ih h)

theorem parent (hd : d.binary) (h : Pulse b s d.out) :
    Pulse b s d.left ∨ Pulse b s d.right := by
  have ha : ∀ a l l' r r' : Bool, (l && r) = a → (l' && r') = !a →
      l = a ∧ l' = !a ∨ r = a ∧ r' = !a := by decide
  have ho : ∀ a l l' r r' : Bool, (l || r) = a → (l' || r') = !a →
      l = a ∧ l' = !a ∨ r = a ∧ r' = !a := by decide
  rcases hd with hd|hd
  · rw [hd] at h
    exact ha _ _ _ _ _ h.1 h.2
  rw [hd] at h
  exact ho _ _ _ _ _ h.1 h.2

structure Exit (E : Pool (r+1)) (b : Bool) (s : BitString r) (d : Node (r+1)) : Prop where
  fresh : d.out ∉ E
  pulse : Pulse b s d.out
  via : ∃ u ∈ E, d.reads u ∧ Pulse b s u

theorem boundary {E : Pool (r+1)} (hi : ∀ i, Pulse b s (source i) → source i ∈ E)
    (hz : ∀ u ∈ flipped p, Pulse b s u → u ∈ E)
    (hw : w ∈ available interpretation p) (he : w ∉ E) (h : Pulse b s w) :
    ∃ d ∈ nodes p, Exit E b s d := by
  induction p generalizing w with
  | empty =>
    obtain ⟨i,rfl⟩ := hw
    cases i with
    | input j => exact (he (hi j h)).elim
    | gate j => exact Fin.elim0 j
  | gate p l ih =>
    have lift {u : Wire (r+1)} (hu : u ∈ available interpretation p)
        (hne : u ∉ E) (hm : Pulse b s u) : ∃ d ∈ nodes (p.gate l), Exit E b s d := by
      obtain ⟨d,hd,ha⟩ := ih (fun x hx => hz x (mem_flipped _ _ hx)) hu hne hm
      exact ⟨d,nodes_step p l hd,ha⟩
    rcases Set.mem_insert_iff.mp (available_step p l hw) with rfl|hw
    · obtain ⟨o,v⟩ := l
      let a := fun i => p.wireFunction interpretation (v i)
      cases o with
      | const c => exact (h.live ⟨c,rfl⟩).elim
      | not =>
        apply (he (hz _ ?_ h)).elim
        rw [flipped,dite_eq_left rfl]
        exact Set.mem_insert _ _
      | and | or =>
        let d := node _ a
        have hd : d ∈ nodes (p.gate ⟨_,v⟩) := by
          rw [nodes,ite_eq_left (by rfl)]
          exact mem_insert_self _ _
        rcases parent (binary hd) h with hl|hr
        · by_cases hn : d.left ∈ E
          · exact ⟨d,hd,he,h,_,hn,Or.inl rfl,hl⟩
          exact lift ⟨v 0,rfl⟩ hn hl
        by_cases hn : d.right ∈ E
        · exact ⟨d,hd,he,h,_,hn,Or.inr rfl,hr⟩
        exact lift ⟨v 1,rfl⟩ hn hr
    exact lift hw he h

theorem source_pulse {i : Fin (r+1)} (h : Pulse b s (source i)) :
    i = 0 ∧ b = false := by
  cases i using Fin.cases
  · simpa [Pulse,source,Xor.pin] using h
  next j =>
    have h' : s j = b ∧ s j = !b := by simpa [Pulse,source,Xor.pin] using h
    exact ((by decide : ∀ a b : Bool, a = b ∧ a = !b → False) _ _ h').elim

theorem Lone.no_up (H : Lone p z) (h : u ∈ flipped p) : ¬Pulse false s u := by
  rw [H.prefix.1 u h]
  intro hz
  have he := H.mono (pin_mono (Bool.false_le true) (le_refl s))
  simp only [Function.comp_apply,hz.1,hz.2] at he
  exact (by decide : ¬true ≤ false) he

theorem positive_exit {E : Pool (r+1)} (hi : source 0 ∈ E)
    (hz : ∀ u ∈ flipped p, ¬Pulse false s u)
    (hw : w ∈ available interpretation p) (he : w ∉ E) (h : Pulse false s w) :
    ∃ d ∈ nodes p, Exit E false s d := by
  refine boundary (s:=s) (b:=false) ?_ (fun v hv h => (hz _ hv h).elim) hw he h
  exact fun _ hs => (source_pulse hs).1.symm ▸ hi

end Apex


end Toggle

end QGCT.Gap.PairTests.Isolation.Guard
