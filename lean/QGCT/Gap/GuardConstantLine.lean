module

public import QGCT.Gap.GuardConstantPair

/-!
# Replaying a removed line of the original type

When the original line produced a constant, the replay
produces that very same constant. All former values stay
available while the line is added.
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


variable {o : Op} {z : Fin (signature.Arity o) → Wire n}

theorem static_line (hv : ∀ j, z j ∈ available interpretation p)
    (he : applyGate o z = fun _ => c) (hq : Clean p q) (hw : Stores p s)
    (ht : q.cost notCost ≤ s.cost notCost) :
    ∃ z' : Fin (signature.Arity o) → Wire r,
      (∀ j, z' j ∈ available interpretation s) ∧ applyGate o z' = fun _ => c := by
  cases o with
  | const b =>
    have hb : b = c := congrFun he (ground n)
    subst c
    exact ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j,rfl⟩
  | not =>
    have hs : z 0 = fun _ => !c := by
      funext x
      have hh : (!(z 0 x)) = c := congrFun he x
      rw [← hh,Bool.not_not]
    have hc : (fun _ => !c) ∈ available interpretation p := hs ▸ hv 0
    exact ⟨fun _ _ => !c,fun _ => hw _ hc,funext fun _ => Bool.not_not _⟩
  | and =>
    obtain ⟨x,hx,y,hy,hxy⟩ := binary (· && ·) (by decide) (by decide)
      (hv 0) (hv 1) (fun a => congrFun he a) hq hw ht
    exact ⟨fun j => if j.val = 0 then x else y,fun j => by dsimp only; split <;> assumption,funext hxy⟩
  | or =>
    obtain ⟨x,hx,y,hy,hxy⟩ := binary (· || ·) (by decide) (by decide)
      (hv 0) (hv 1) (fun a => congrFun he a) hq hw ht
    exact ⟨fun j => if j.val = 0 then x else y,fun j => by dsimp only; split <;> assumption,funext hxy⟩

theorem replay (hr : 0 < r) (l : Line signature n k) (hq : Clean p q)
    (hw : Stores p s) (ht : q.cost notCost ≤ s.cost notCost) :
    ∃ t : Program signature r (i+1), available interpretation s ⊆ available interpretation t ∧
      Stores (p.gate l) t ∧ ∀ w, t.cost w = s.cost w + w l.op := by
  let v := fun j => p.wireFunction interpretation (l.wires j)
  have hv (j) : v j ∈ available interpretation p := ⟨l.wires j,rfl⟩
  have hh : ∃ v' : Fin (signature.Arity l.op) → Wire r,
      (∀ j, v' j ∈ available interpretation s) ∧
      ∀ c : Bool, applyGate l.op v = (fun _ => c) → applyGate l.op v' = fun _ => c := by
    by_cases h : Static (applyGate l.op v)
    · obtain ⟨c,hc⟩ := h
      obtain ⟨v',hv',he⟩ := static_line hv hc hq hw ht
      refine ⟨v',hv',?_⟩
      intro b hb
      have hcb : c = b := congrFun (hc.symm.trans hb) (ground n)
      exact hcb ▸ he
    exact ⟨fun _ => source ⟨0,hr⟩,fun _ => ⟨.input _,rfl⟩,fun b hb => (h ⟨b,hb⟩).elim⟩
  obtain ⟨v',hv',he⟩ := hh
  obtain ⟨t,ht,ht',hc⟩ := Slices.Full.append s l.op v' hv'
  refine ⟨t,ht,?_,hc⟩
  intro c h
  rcases Set.mem_insert_iff.mp (available_step p l h) with ha|ha
  · exact (he c ha.symm) ▸ ht'
  exact ht (hw _ ha)

end Constants

end QGCT.Gap.PairTests.Isolation.Guard
