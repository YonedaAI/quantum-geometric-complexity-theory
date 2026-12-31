module

public import QGCT.Quantum.SatBlockFrame

/-!
# Publishing a charged value and finishing a private stack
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

def raw (n : ℕ) : Set (BooleanFunction n) :=
  {f | ∃ i, f = fun x => x i}

theorem start {a : Fin n → Fin L} (ha : ∀ x, e x ∘ a = x) (η : ℕ → ℕ) :
    Ready e η (raw n) [] 0 0 := by
  let U := (univ : Finset (Fin L)).image (Wire.input (gateCount:=0))
  refine ⟨0,.empty,U,[],le_rfl,?_,rfl,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨.input (a i),mem_image_of_mem _ (mem_univ _),funext fun x => congrFun (ha x) i⟩
  · intro w _
    simp [readers]
  apply Nat.le_zero.mpr
  exact sum_eq_zero fun w hw => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    rfl

lemma Ready.publish (h : Ready e η S (f :: R) g p) (hb : η (minimum f) ≤ b) :
    Ready e η (insert f S) R g (p+b) := by
  obtain ⟨m,P,U,W,h⟩ := h
  cases W with
  | nil => have hx := h.stack; simp at hx
  | cons w W =>
    obtain ⟨hw,he⟩ := List.cons.inj (show value e P w :: W.map (value e P) = f :: R from h.stack)
    refine ⟨m,P,insert w U,W,h.size,?_,he,?_,?_⟩
    · intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl|hv
      · exact ⟨w,mem_insert_self _ _,hw⟩
      obtain ⟨u,hu,ht⟩ := h.storage v hv
      exact ⟨u,mem_insert_of_mem hu,ht⟩
    · intro u hu
      have hx := h.privateUse u (fun h => hu (mem_insert_of_mem h))
      rw [List.count_cons] at hx
      omega
    by_cases hx : w ∈ U
    · rw [insert_eq_of_mem hx]
      exact h.bound.trans (Nat.le_add_right _ _)
    rw [sum_insert hx,add_comm]
    refine Nat.add_le_add h.bound ?_
    cases w with
    | input => exact Nat.zero_le _
    | gate i => rw [price,hw]; exact hb


end QGCT.Quantum.SatBlock
