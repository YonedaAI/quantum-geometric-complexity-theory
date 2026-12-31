module

public import QGCT.Quantum.SpireEleven

/-!
# Protecting a binary reader behind a possible positive relay
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {z : BitString n} {g h v : Fin C.size} {p w : Wire n C.size}
    {b : Bool} {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {U V : Finset (Fin C.size)}
    {t : Fin C.size}

open scoped Classical

variable {f f' : Fin C.size → Form (Wire n C.size)} {μ μ' : Fin n → Fin C.size}
    {T' : Finset (Fin n)} {V' : Finset (Fin C.size)}

/-- An input i has a marker m after modifying Y by f, either directly
or through one private positive relay. The marker itself stays unedited. -/
def Passage (D : Frame C A π) (k : ℕ) (Y : Finset (Fin C.size))
    (f : Fin C.size → Form (Wire n C.size)) (i : Fin n) (m : Fin C.size) : Prop :=
  i ∈ D.active ∧ D.expense (.input i) ≤ k ∧
    ∃ b p w, D.Pair m b w p ∧
    ((w = .input i ∧ D.readers (.input i) ⊆ insert m Y ∧
       ∀ g ∈ Y, Wire.input i ∉ (f g).deps) ∨
      ∃ v ∈ Y, w = .gate v ∧ D.readers (.input i) ⊆ Y ∧
        f v = .pass (.lit (.input i) true) ∧ D.exits v = {m} ∧
        D.expense (.gate v) ≤ k ∧ v ≠ D.out ∧
        ∀ g ∈ Y, g ≠ v → Wire.input i ∉ (f g).deps)

lemma Passage.extend (a : D.Passage k Y f i g)
    (hy : Y ⊆ U) (hg : g ∉ U)
    (hs : ∀ v ∈ U, v ∈ D.live ∧ (f' v).deps ⊆ (D.form v).deps)
    (he : ∀ v ∈ Y, f' v = f v) :
    D.Passage k U f' i g := by
  obtain ⟨ha,hc,b,p,w,hb,hr⟩ := a
  refine ⟨ha,hc,b,p,w,hb,?_⟩
  rcases hr with ⟨rfl,ht,hn⟩|⟨v,hv,rfl,ht,hf,hv',hq,he',hn⟩
  · left
    refine ⟨rfl,ht.trans (insert_subset_insert g hy),?_⟩
    intro t hu h
    have hm := mem_insert.mp (ht (mem_filter.mpr ⟨(hs _ hu).1,(hs _ hu).2 h⟩))
    have hh := hm.resolve_left (ne_of_mem_of_not_mem hu hg)
    rw [he _ hh] at h
    exact hn _ hh h
  right
  refine ⟨v,hy hv,rfl,ht.trans hy,(he _ hv).trans hf,hv',hq,he',?_⟩
  intro t hu ne h
  have hh := ht (mem_filter.mpr ⟨(hs _ hu).1,(hs _ hu).2 h⟩)
  rw [he _ hh] at h
  exact hn _ hh ne h

/-- A simultaneous intervention on disjoint copies of the eleven-gate
configuration. The marker map is injective on the surviving inputs. -/
structure Packet (D : Frame C A π) (k P : ℕ) (X T : Finset (Fin n))
    (Y V : Finset (Fin C.size)) (z : BitString n)
    (f : Fin C.size → Form (Wire n C.size)) (μ : Fin n → Fin C.size) : Prop where
  active : X ⊆ D.active
  apart : Disjoint X T
  clear : Disjoint Y V
  charge : Y ⊆ D.mass
  paired : X.card = 3*T.card
  cost : Y.card = 11*T.card
  reserve : V.card = T.card
  marks : ∀ i ∈ T, μ i ∈ V
  distinct : Set.InjOn μ ↑T
  edits : ∀ g ∈ Y, (f g).deps ⊆ (D.form g).deps ∧
    ∃ R Q, D.EditAt 3 P X Y ∅ Y z g R Q (f g)
  path : ∀ i ∈ T, D.Passage k Y f i (μ i)

end QGCT.Quantum.Residual.Frame
