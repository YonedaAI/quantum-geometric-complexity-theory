module

public import QGCT.Gap.SpectrumConstruct

/-!
# Placing a finite addition system in a table

Use a single array of indices for variables and a single
array for equations. Unused equations fix a spare variable
to zero. The distinguished variable receives index zero.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Spectrum

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V E I : Type} {n m k b N M : ℕ}

open Separate Separate.Chain

namespace System

variable [Fintype V] [Fintype E]

abbrev width (V E : Type) [Fintype V] [Fintype E] := Fintype.card V + Fintype.card E

def serial (V E : Type) [Fintype V] [Fintype E] : V ↪ Fin (width V E + 1) :=
  ((Fintype.equivFin V).toEmbedding.trans (Fin.castAddEmb _)).trans (Fin.succEmb _)

def row (V E : Type) [Fintype V] [Fintype E] : E ↪ Fin (width V E) :=
  (Fintype.equivFin E).toEmbedding.trans (Fin.natAddEmb _)

variable (A : System V E)

def spare := serial V E A.unit

def wire : V ↪ Fin (width V E + 1) :=
  (serial V E).trans (Equiv.swap A.spare 0).toEmbedding

@[simp] theorem unit_wire : A.wire A.unit = 0 := Equiv.swap_apply_left _ _

theorem wire_ne (v : V) : A.wire v ≠ A.spare := by
  have he : serial V E v ≠ 0 := Fin.succ_ne_zero _
  intro hv
  exact (Equiv.swap A.spare 0).injective.ne he (hv.trans (Equiv.swap_apply_right _ _).symm)

def column (f : E → V) : Fin (width V E) → Fin (width V E + 1) :=
  Function.extend (row V E) (A.wire ∘ f) (fun _ => A.spare)

@[simp] theorem data (f : E → V) (e : E) : A.column f (row V E e) = A.wire (f e) :=
  (row V E).injective.extend_apply _ _ _

theorem padding (f : E → V) (r : Fin (width V E)) (hr : ¬ ∃ e, row V E e = r) :
    A.column f r = A.spare := Function.extend_apply' _ _ r hr

def table : Table (width V E) := ⟨A.column A.x,A.column A.y,A.column A.z⟩

theorem table_iff (N : ℕ) : A.table.system.Accepts N ↔ A.Accepts N := by
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s ∘ A.wire,fun v => hs.bounded _,?_,?_⟩
    · rw [Function.comp_apply,unit_wire]
      exact hs.start
    intro e
    simpa only [table,Table.system,A.data,Function.comp_apply] using hs.add (row V E e)
  rintro ⟨t,ht⟩
  let s := Function.extend A.wire t (fun _ => 0)
  have hp (v : V) : s (A.wire v) = t v := A.wire.injective.extend_apply _ _ _
  have hz : s A.spare = 0 :=
    Function.extend_apply' _ _ A.spare (fun ⟨v,hv⟩ => A.wire_ne v hv)
  refine ⟨s,?_,?_,?_⟩
  · intro i
    by_cases h : ∃ v, A.wire v = i
    · obtain ⟨v,rfl⟩ := h
      rw [hp]
      exact ht.bounded _
    have he : s i = 0 := Function.extend_apply' _ _ i h
    exact he.le.trans (Nat.zero_le _)
  · change s 0 = N
    rw [← A.unit_wire,hp,ht.start]
  intro r
  change s (A.column A.x r) + s (A.column A.y r) = s (A.column A.z r)
  by_cases h : ∃ e, row V E e = r
  · obtain ⟨e,rfl⟩ := h
    rw [A.data,A.data,A.data,hp,hp,hp,ht.add]
  rw [A.padding _ r h,A.padding _ r h,A.padding _ r h,hz,Nat.zero_add]

end System

end QGCT.Gap.Cover.Spectrum
