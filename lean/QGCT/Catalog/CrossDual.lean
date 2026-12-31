module

public import QGCT.Catalog.CrossFull

/-!
# Duality preserves actual full intervals

Flip all input bits and complement the output. This fixes the input
projections and interchanges the two binary gates. It exchanges
one-sided supports with one-sided zero sets.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Cross

variable {S A : Pool m} {f : BooleanFunction m}

def dual (f : BooleanFunction m) : BooleanFunction m := fun x => !f (fun i => !x i)

@[simp] theorem dual_dual (f : BooleanFunction m) : dual (dual f) = f := by
  funext x
  simp [dual]

def dualPool (A : Pool m) : Pool m := {f | dual f ∈ A}

@[simp] theorem dual_in (f : BooleanFunction m) (A : Pool m) :
    dual f ∈ dualPool A ↔ f ∈ A := by simp [dualPool]

@[simp] theorem dual_pool (A : Pool m) : dualPool (dualPool A) = A := by
  ext f
  simp [dualPool]

theorem dual_mono {A S : Pool m} (h : A ⊆ S) : dualPool A ⊆ dualPool S :=
  fun _ hx => h hx

theorem dual_input (h : inputs m ⊆ A) : inputs m ⊆ dualPool A := by
  rintro _ ⟨i,rfl⟩
  exact h ⟨i,by funext; simp [dual]⟩

theorem dual_next (h : Next (dualPool A) f) : Next A (dual f) := by
  obtain ⟨o,v,hv,rfl⟩ := h
  change ∀ u, dual (v u) ∈ A at hv
  unfold dual
  cases o with
  | const b => exact ⟨.const (!b),Fin.elim0,fun i => Fin.elim0 i,rfl⟩
  | not => simpa [dual,applyGate,interpretation] using Next.not (hv 0)
  | and => simpa [dual,applyGate,interpretation] using Next.or (hv 0) (hv 1)
  | or => simpa [dual,applyGate,interpretation] using Next.and (hv 0) (hv 1)

theorem dual_internal (h : Internal S) : Internal (dualPool S) := by
  refine ⟨dual_input h.1,fun A ha => ?_⟩
  have hc : ClosedInside S (dualPool A) := by
    refine ⟨dual_input ha.input,?_⟩
    exact fun {f} hf hg => ha.step ((dual_in _ _).mpr hf) (dual_next hg)
  intro f hf
  exact (dual_in _ _).mp (h.2 _ hc hf)

theorem dual_full (h : FullInterval S) : FullInterval (dualPool S) := by
  intro B hb
  have hu : S ⊆ dualPool B := by simpa using dual_mono hb
  simpa using dual_internal (h _ hu)

end Cross

end QGCT.Catalog
