module

public import QGCT.Quantum.CliffExtend

/-!
# Maximal simultaneous tests leave no fresh local restriction
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i : Fin n} {h : Fin C.size} {c : Bool} {Y : Finset (Fin C.size)} {S T : Finset (Fin n)}
    {U L : Finset (Fin C.size)} {X' : Finset (Fin n)} {Y' : Finset (Fin C.size)}

open scoped Classical

variable {E : Frame C A π} {R R' : Finset (Fin n)}
variable {J J' : Finset (Fin C.size)}

namespace Probe

variable (a : D.Probe k P T)

lemma pressure (X : Finset (Fin n)) (Y : Finset (Fin C.size)) :
    D.pressure (X ∪ a.inputs) (Y ∪ a.gates) ≤ D.pressure X Y + 10*T.card := by
  unfold Frame.pressure inputs gates
  have := card_union_le X (a.assigned ∪ a.kept)
  have := card_union_le Y (a.paid ∪ a.reserve)
  have := card_union_le a.assigned a.kept
  have := card_union_le a.paid a.reserve
  have := a.price
  have := a.gain
  have := a.spare
  have := a.fee
  omega

def empty (D : Frame C A π) (k P : ℕ) : D.Probe k P ∅ where
  assigned := ∅
  kept := ∅
  paid := ∅
  reserve := ∅
  disable := ∅
  bits := fun _ => false
  label := id
  gate := fun _ => D.out
  active := by simp
  apart := by simp
  clear := by simp
  kills := by simp
  charge := by simp
  retain := by simp
  bolts := by simp
  spare := by simp
  fee := by simp
  price := rfl
  gain := rfl
  edits := by simp
  later := fun _ _ => ⟨by simp,fun _ _ _ _ h => h,by simp⟩

end Probe

def NoProbe (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n)) (Y : Finset (Fin C.size)) :=
  ∀ i (a : D.Probe k P {i}), Disjoint X a.inputs → Disjoint Y a.gates → False

lemma NoProbe.mono (h : D.NoProbe k P X Y) (hx : X ⊆ S) (hy : Y ⊆ U) :
    D.NoProbe k P S U := fun _ a dx dy => h _ a (dx.mono_left hx) (dy.mono_left hy)

theorem harvest (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n)) (Y : Finset (Fin C.size)) :
    ∃ T X' Y', Nonempty (D.Probe k P T) ∧ X ⊆ X' ∧ Y ⊆ Y' ∧
      D.NoProbe k P X' Y' ∧ D.pressure X' Y' ≤ D.pressure X Y + 10*T.card := by
  let L := D.active.powerset.filter fun T => Nonempty (D.Probe k P T)
  have mem {T} (a : D.Probe k P T) : T ∈ L :=
    mem_filter.mpr ⟨mem_powerset.mpr a.sub,⟨a⟩⟩
  obtain ⟨T,hT,hmax⟩ := exists_max_image L Finset.card ⟨_,mem (Probe.empty D k P)⟩
  obtain ⟨a⟩ := (mem_filter.mp hT).2
  refine ⟨T,X ∪ a.inputs,Y ∪ a.gates,⟨a⟩,subset_union_left,subset_union_left,?_,a.pressure _ _⟩
  intro i b' hx hy
  have dx : Disjoint a.inputs b'.inputs := hx.mono_left subset_union_right
  have dy : Disjoint a.gates b'.gates := hy.mono_left subset_union_right
  have hn : i ∉ T := fun h => disjoint_left.mp dx (mem_union_right _ (a.keep h))
    (mem_union_right _ (b'.keep (mem_singleton_self _)))
  obtain ⟨c⟩ := a.grow b' dx dy
  have := hmax _ (mem c)
  rw [card_insert_of_notMem hn] at this
  omega

end QGCT.Quantum.Residual.Frame
