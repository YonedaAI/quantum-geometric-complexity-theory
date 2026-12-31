module

public import QGCT.Quantum.SatBlockStorage

/-!
# Preserving the exact reader invariant under gate addition
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatBlock

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L k m d g p b s : ℕ} {e : BitString n → BitString L}
    {f h : BooleanFunction n} {η : ℕ → ℕ}
    {S T : Set (BooleanFunction n)} {A B : Finset (Fin n)} {R : List (BooleanFunction n)}
    {P : Program signature L m} {w : Wire L m}

variable {U : Finset (Wire L m)} {W : List (Wire L m)}

variable {l : Line signature L m}

lemma value_cast (e : BitString n → BitString L) (P : Program signature L m)
    (l : Line signature L m) (w : Wire L m) :
    value e (P.gate l) w.castSucc = value e P w :=
  funext fun _ => Program.trace_gate_castSucc _ _ _ _ _

lemma price_cast (e : BitString n → BitString L) (η : ℕ → ℕ) (P : Program signature L m)
    (l : Line signature L m) (w : Wire L m) :
    price e η (P.gate l) w.castSucc = price e η P w := by
  cases w with
  | input => rfl
  | gate i => exact congrArg (fun f => η (minimum f)) (value_cast e P l (.gate i))

def push (W : List (Wire L m)) := fresh L m :: W.map Wire.castSucc

lemma push_old (W : List (Wire L m)) (w : Wire L m) :
    (push W).count w.castSucc = W.count w := by
  rw [push,List.count_cons,List.count_map_of_injective _ _ Wire.castSucc_injective]
  simp [Ne.symm (old_ne w)]

lemma push_new (W : List (Wire L m)) : (push W).count (fresh L m) = 1 := by
  have h : fresh L m ∉ W.map Wire.castSucc := by
    intro hx
    obtain ⟨w,_,he⟩ := List.mem_map.mp hx
    exact old_ne w he
  rw [push,List.count_cons,List.count_eq_zero.mpr h]
  simp

lemma Frame.append {T : List (Wire L m)} {Q : List (BooleanFunction n)}
    (h : Frame e η P U W S R g p)
    (hT : T.map (value e P) = Q)
    (hW : ∀ w, W.count w = T.count w + incidence l w)
    (hx : value e (P.gate l) (fresh L m) = f) :
    Ready e η S (f :: Q) (g+1) p := by
  refine ⟨m+1,P.gate l,U.image Wire.castSucc,push T,Nat.succ_le_succ h.size,?_,?_,?_,?_⟩
  · intro f hf
    obtain ⟨w,hw,he⟩ := h.storage f hf
    exact ⟨w.castSucc,mem_image_of_mem _ hw,(value_cast e P l w).trans he⟩
  · rw [push,List.map_cons,hx,List.map_map]
    have hv : value e (P.gate l) ∘ Wire.castSucc = value e P := funext (value_cast _ _ _)
    rw [hv,hT]
  · intro w hw
    rcases cases_wire w with rfl|⟨u,rfl⟩
    · rw [readers_fresh,push_new]
    rw [readers_cast,push_old]
    have ht := h.privateUse u (fun hu => hw (mem_image_of_mem _ hu))
    rw [hW] at ht
    omega
  rw [sum_image (Wire.castSucc_injective.injOn)]
  simpa only [price_cast] using h.bound


end QGCT.Quantum.SatBlock
