module

public import QGCT.Gap.GuardPackWeights
public import QGCT.Gap.MaskSharp

/-!
# Inversion signals sensitive to a fresh XOR coordinate

A negative response of the circuit forces an inversion
whose operand is increasing and genuinely sensitive in
the distinguished bit. Preserve the whole complementary
pair for both restrictions when both cofactors vary.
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


def flipped : {k : ℕ} → Program signature n k → Pool n
  | _, .empty => ∅
  | _, .gate q ⟨o,v⟩ =>
    if h : o = .not then
      insert (applyGate .not (fun i => q.wireFunction interpretation (v (h ▸ i)))) (flipped q)
    else flipped q

theorem mem_flipped (p : Program signature n k) (l : Line signature n k) :
    flipped p ⊆ flipped (p.gate l) := by
  obtain ⟨o,v⟩ := l
  rw [flipped]
  split
  · exact Set.subset_insert _ _
  exact Set.Subset.rfl

theorem both (h : f ∈ flipped t) :
    f ∈ available interpretation t ∧ Bool.not ∘ f ∈ available interpretation t := by
  induction t with
  | empty => exact (Set.notMem_empty _ h).elim
  | gate p l ih =>
    have step (hf : f ∈ flipped p) :
        f ∈ available interpretation (p.gate l) ∧ Bool.not ∘ f ∈ available interpretation (p.gate l) :=
      ⟨Constants.prior _ _ (ih hf).1,Constants.prior _ _ (ih hf).2⟩
    obtain ⟨o,v⟩ := l
    rw [flipped] at h
    split at h
    · next he =>
      subst o
      rcases Set.mem_insert_iff.mp h with rfl|h
      · have hh : (Bool.not ∘ applyGate Op.not (fun j => p.wireFunction interpretation (v j))) =
            p.wireFunction interpretation (v 0) := by
          funext x
          exact Bool.not_not _
        refine ⟨⟨.gate (Fin.last _),?_⟩,?_⟩
        · rw [Program.wireFunction_gate,Program.gateFunction_gate_last]
          rfl
        rw [hh]
        exact Constants.prior _ _ ⟨v 0,rfl⟩
      exact step h
    exact step h

def Rising (w : Wire (r+1)) : Prop :=
  w ∘ Xor.pin false < w ∘ Xor.pin true

theorem mono_of_none (hp : ∀ z ∈ flipped p, ¬Rising (Bool.not ∘ z))
    (hw : w ∈ available interpretation p) :
    w ∘ Xor.pin false ≤ w ∘ Xor.pin true := by
  induction p generalizing w with
  | empty =>
    obtain ⟨v,rfl⟩ := hw
    cases v with
    | gate i => exact Fin.elim0 i
    | input i =>
      intro s
      change Xor.pin false s i ≤ Xor.pin true s i
      cases i using Fin.cases <;> simp [Xor.pin]
  | gate p l ih =>
    have hh := fun z hz => hp z (mem_flipped p l hz)
    rcases Set.mem_insert_iff.mp (available_step p l hw) with rfl|hw
    · obtain ⟨o,v⟩ := l
      let y := fun j => p.wireFunction interpretation (v j)
      have hv (j) : y j ∘ Xor.pin false ≤ y j ∘ Xor.pin true := ih hh ⟨v j,rfl⟩
      cases o with
      | const b => exact le_rfl
      | and =>
        intro s
        exact inf_le_inf (hv 0 s) (hv 1 s)
      | or =>
        intro s
        exact sup_le_sup (hv 0 s) (hv 1 s)
      | not =>
        have hz : applyGate Op.not y ∈ flipped (p.gate ⟨Op.not,v⟩) := by
          rw [flipped,dite_eq_left rfl]
          exact Set.mem_insert _ _
        have he := hp _ hz
        rw [show Bool.not ∘ applyGate Op.not y = y 0 from funext fun _ => Bool.not_not _] at he
        have h : y 0 ∘ Xor.pin false = y 0 ∘ Xor.pin true :=
          (hv 0).eq_of_not_lt he
        exact le_of_eq (funext fun s => congrArg Bool.not (congrFun h s))
    exact ih hh hw

theorem rising (hg : ¬Static g) (hp : balancedLift g ∈ available interpretation p) :
    ∃ z ∈ flipped p, Rising (Bool.not ∘ z) := by
  by_contra! h
  obtain ⟨s,hs⟩ := nonstatic_values hg true
  have hm := mono_of_none h hp s
  simp [Xor.pin,hs] at hm
  exact (by decide : ¬true ≤ false) hm

end Toggle

end QGCT.Gap.PairTests.Isolation.Guard
