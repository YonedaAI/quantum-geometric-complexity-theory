module

public import QGCT.Gap.GuardXorFive

/-!
# An exact prefix and a promised suffix

On one pin setting retain the inverter exactly. On
later wires require agreement only where its output is
opposite that setting. Every wire with the wrong corner
value is constant on this promise.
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



def rows (z : Wire (r+1)) (c : Bool) (s : BitString r) :=
  if z (Xor.pin c s) = !c then s else corner r c

def slice (z : Wire (r+1)) (c : Bool) := Xor.pin c ∘ rows z c

theorem slice_value (ho : opposite c z) (s : BitString r) : z (slice z c s) = !c := by
  unfold slice
  simp only [Function.comp_apply,rows]
  split
  · assumption
  exact adverse ho

theorem pin_corner (c : Bool) : Xor.pin c (corner r c) = corner (r+1) c := by
  funext i
  cases i using Fin.cases <;> simp [Xor.pin,corner]

theorem promise_flat (H : Lone p z) (ho : opposite c z)
    (hw : w ∈ available interpretation p) (hb : Bad c w) : Flat (slice z c) w := by
  rcases hb with h|h
  · exact fun s => (h (rows z c s)).trans (h (rows z c _)).symm
  suffices hh : ∀ s, w (slice z c s) = !c from fun s => (hh s).trans (hh _).symm
  intro s
  have hz := adverse ho
  have hh := adverse h
  rw [pin_corner] at hz hh
  cases c with
  | false =>
    have he := H.compare (above_corner (slice z false s))
      (by rw [hz,slice_value ho]) hw
    rw [hh] at he
    exact le_antisymm (Bool.le_true _) he
  | true =>
    have he := H.compare (below_corner (slice z true s))
      (by rw [hz,slice_value ho]) hw
    rw [hh] at he
    exact le_antisymm he (Bool.false_le _)

theorem supply_of_carry {q : Program signature r m} (z : Wire (r+1))
    (h : Carry (Xor.pin c) q w) : Supply (rows z c) (slice z c) q w := by
  intro hh
  refine ⟨_,h ?_,rfl⟩
  rcases hh with hh|hh
  · exact Or.inl fun he =>
      hh (fun s => (he (rows z c s)).trans (he (rows z c _)).symm)
  exact Or.inr hh

theorem through_not {q : Program signature (r+1) k} (hn : flipped q = ∅)
    (hv : Bool.not ∘ z ∈ available interpretation q) (hl : ¬Flat (Xor.pin c) z) :
    ∃ j, ∃ Q : Program signature r (j+1), z ∘ Xor.pin c ∈ available interpretation Q ∧
      (∀ w ∈ available interpretation q, Carry (Xor.pin c) Q w) ∧
      j + (lost (Bad c) q).card ≤ k := by
  obtain ⟨j,w,hw,hj⟩ := project_lost (Xor.pin_minor c) q (Bad c)
    (fun _ hh => flat_of_mono (monotone_of_none hn hh))
  have hs : ¬Flat (Xor.pin c) (Bool.not ∘ z) := by
    intro h
    apply hl
    intro s
    simpa using h s
  have hx := hw _ hv (Or.inl hs)
  obtain ⟨Q,hQ,hv,_⟩ := Slices.Full.append w .not (fun _ => (Bool.not ∘ z) ∘ Xor.pin c)
    (fun _ => hx)
  refine ⟨j,Q,?_,fun u h he => hQ (hw u h he),hj⟩
  have he : applyGate .not (fun _ => (Bool.not ∘ z) ∘ Xor.pin c) = z ∘ Xor.pin c :=
    funext fun _ => Bool.not_not _
  exact he ▸ hv

theorem sliced (H : Lone p z) (ho : opposite c z) (hl : ¬Flat (Xor.pin c) z) :
    ∃ j, ∃ Q : Program signature r j, z ∘ Xor.pin c ∈ available interpretation Q ∧
      (∀ w ∈ available interpretation p, Supply (rows z c) (slice z c) Q w) ∧
      j + (lost (Bad c) p).card ≤ k := by
  induction p with
  | empty => exact (Set.notMem_empty _ H.mem).elim
  | gate p l ih =>
    have hc := H.one
    rw [Program.cost_gate] at hc
    by_cases hp : z ∈ flipped p
    · obtain ⟨j,Q,hz,hq,hj⟩ := ih ⟨hp,by omega⟩
      let v := fun i => p.wireFunction interpretation (l.wires i)
      obtain ⟨m,W,hW,ha,hm,_⟩ := Promise.step Q l.op v (fun i => hq _ ⟨l.wires i,rfl⟩)
      have hr : (lost (Bad c) (p.gate l)).card ≤ (lost (Bad c) p).card +
          credit (slice z c) l.op v := lost_step l (fun _ h => promise_flat H ho h)
      refine ⟨m,W,hW hz,?_,by omega⟩
      intro a hh
      rcases Set.mem_insert_iff.mp (available_step p l hh) with rfl|hw
      · exact ha
      intro he
      obtain ⟨u,hu,hh⟩ := hq _ hw he
      exact ⟨u,hW hu,hh⟩
    have hz := H.mem
    obtain ⟨o,v⟩ := l
    rw [flipped] at hz
    split at hz
    · next he =>
      subst o
      change p.cost notCost + 1 ≤ 1 at hc
      have hn := no_flip (t:=p) (by omega)
      have heq := (Set.mem_insert_iff.mp hz).resolve_right hp
      have hv : Bool.not ∘ z ∈ available interpretation p := by
        rw [heq]
        exact ⟨v 0,funext fun _ => (Bool.not_not _).symm⟩
      obtain ⟨j,Q,hQ,hq,hj⟩ := through_not hn hv hl
      refine ⟨_,Q,hQ,?_,?_⟩
      · intro w hw
        apply supply_of_carry
        rcases Set.mem_insert_iff.mp (available_step p _ hw) with rfl|hw
        · exact fun _ => heq ▸ hQ
        exact hq _ hw
      have hnodes : nodes (p.gate ⟨Op.not,v⟩) = nodes p := by
        rw [nodes,ite_eq_right (by exact Nat.zero_ne_one)]
      unfold lost at *
      rw [hnodes]
      omega
    exact (hp hz).elim

end Apex


end Toggle

end QGCT.Gap.PairTests.Isolation.Guard
