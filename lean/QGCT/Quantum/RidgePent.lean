module

public import QGCT.Quantum.RidgeVital

/-!
# Uniform assignments with paired exits
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {d : ℕ} {f : Form (Wire n C.size)}
    {U V : Finset (Fin C.size)} {t l : Fin C.size} {α β : Fin n}

open scoped Classical

variable {F : Finset (Fin C.size)}

def Repeated (D : Frame C A π) (k : ℕ) (X : Finset (Fin n)) (Y F : Finset (Fin C.size)) :=
  ∃ i ∈ D.doubles k X Y, ∃ g ∈ F, ∃ h ∈ F, D.Twins i g h

/-- All labels have a leaf of the same polarity. Every internal
gate takes b when these labels are b. -/
structure Uniform (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (b : Bool)
    (U V F : Finset (Fin C.size)) : Prop extends D.Coated k P X Y T T b U V F where
  represented_bit : ∀ i ∈ T, ∃ g ∈ U, ∃ p, D.Pair g b (.input i) p
  test_wide : D.Regular k (8*P) X Y
  affordable_k : 100 ≤ k
  positive : 1 ≤ P

structure Pent (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (b : Bool)
    (U V F : Finset (Fin C.size)) : Prop extends D.Painted k P X Y T T b U V F,
      D.Uniform k P X Y T b U V F

namespace Uniform

variable (a : D.Uniform k P X Y T b U V F)

include a

lemma returned (hg : g ∈ F ∩ D.marks T) : ∃ i p, D.Pair g (!b) (.input i) p := by
  obtain ⟨hf,hg⟩ := mem_inter.mp hg
  obtain ⟨i,hi,hr⟩ := mem_biUnion.mp hg
  obtain ⟨h,hh,w,hp⟩ := a.represented_bit _ hi
  have hn := ne_of_mem_of_not_mem hh (a.outside_inputs hf)
  exact ⟨i,a.other (mem_sdiff.mp (a.targets hi)).1 ⟨hp.left,hr,hn⟩ hp⟩

lemma outside (hg : g ∈ F) (hp : D.Pair g b (.input i) w) : g ∉ D.marks T := by
  intro h
  obtain ⟨_,_,ht⟩ := a.returned (mem_inter.mpr ⟨hg,h⟩)
  have := hp.bit ht
  cases b <;> cases this

lemma not_equal (hg : g ∈ F) (hp : D.Pair g b (.input i) w)
    (hh : h ∈ F ∩ D.marks T) (hv : v ∈ D.exits g) (he : q ∈ D.exits h) : v ≠ q := by
  obtain ⟨j,p,hq⟩ := a.returned hh
  rintro rfl
  obtain ⟨α,ha,t,ht⟩ := front (a.fresh hg)
  obtain ⟨β,hb,l,hl⟩ := front (a.fresh (mem_inter.mp hh).1)
  obtain ⟨c,u,hu⟩ := a.pair ha ht
  obtain ⟨d,f,hf⟩ := a.pair hb hl
  obtain ⟨_,h₁⟩ := a.successor ha ht hu hv
  obtain ⟨_,h₂⟩ := a.successor hb hl hf he
  rw [hu.bit hp] at h₁
  rw [hf.bit hq] at h₂
  have := h₁.bit h₂
  cases b <;> cases this

end Uniform

namespace Pent

structure Comparator (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (b : Bool)
    (U V F : Finset (Fin C.size)) (β : Fin n) (g h q u : Fin C.size) : Prop
    extends D.Uniform k P X Y T b U V F where
  label : β ∈ D.doubles k X Y
  readers : D.Twins β g h
  first : g ∈ F
  second : h ∈ F
  color : ∃ w, D.Pair g b (.input β) w
  before : q ∈ D.exits g
  after : u ∈ D.exits h

end Pent

lemma Uniform.comparator (a : D.Uniform k P X Y T b U V F) (hp : D.Repeated k X Y F) :
    ∃ β g h q u, Pent.Comparator D k P X Y T b U V F β g h q u := by
  obtain ⟨i,hi,g,hg,h,hh,he⟩ := hp
  obtain ⟨g,hg,h,hh,he,hc⟩ := a.twin_pick hi hg hh he b
  obtain ⟨q,hq⟩ := a.exit (safe_front (a.fresh hg)).clear
  obtain ⟨u,hu⟩ := a.exit (safe_front (a.fresh hh)).clear
  exact ⟨_,_,_,_,_,a,hi,he,hg,hh,hc,hq,hu⟩

end QGCT.Quantum.Residual.Frame
