module

public import QGCT.Quantum.ResidualJoin

/-!
# Structural consequences of singleton variations and swaps
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}

variable {r s t l : Fin C.size}

def singles (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) :=
  (D.selected k X Y).filter fun i => (D.readers (.input i)).card ≤ 1

def doubles (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) := D.selected k X Y \ D.singles k X Y

def frontline (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) :=
  (D.doubles k X Y).biUnion fun i => D.readers (.input i)

def rest (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) := D.live \ D.frontline k X Y

/-- Distinct direct readers and an exit beyond the direct readers
for each two-input merge. These are the only structural consequences
needed from the two-assignment estimates. -/
structure Separated (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) : Prop where
  separate : ∀ {i j g r s}, i ∈ D.selected k X Y → j ∈ D.selected k X Y →
    D.Twins i g r → D.Twins j g s → i = j
  beyond : ∀ {i j g r h s q b}, D.Join k P X Y i j g r h s q b →
    ∃ t ∈ D.rest k X Y, Wire.gate q ∈ (D.form t).deps

structure Regular (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) : Prop extends D.Rules P X Y where
  routed : D.sealed P X Y ∨ D.Separated k P X Y
  test : D.SwapTest k
  vary : ∀ i ∈ D.selected k X Y, ∀ Q : Finset (Fin n), i ∉ Q → Q.card ≤ k*P+1 →
    ∀ z : BitString n, ∃ x y, π x ∧ π y ∧ Fixed x z Q ∧ Varies x y {i} ∧ sig C D.out x ≠ sig C D.out y

namespace Regular

variable (a : D.Regular k P X Y)

include a

lemma unique (ht : D.SwapTest k) (hi : i ∈ D.selected k X Y) (hj : j ∈ D.selected k X Y)
    (hr : D.Twins i g r) (hs : D.Twins j g s) : i = j :=
  a.routed.elim (fun h => a.toRules.unique_of_sealed h ht hi hj hr hs)
    (fun h => h.separate hi hj hr hs)

lemma receives (hi : i ∈ D.selected k X Y) : (D.readers (.input i)).Nonempty := by
  have hn : i ∉ D.locks i := fun h => disjoint_left.mp (D.locked_free _) h (active_selected hi)
  obtain ⟨x,y,px,py,hx,hv,he⟩ := a.vary _ hi _ hn
    ((D.lock_cost a.bound (affordable hi)).trans (Nat.le_succ _)) D.z
  obtain ⟨j,hj,r,hr,_⟩ := D.earliestOn px py (singleton_subset_iff.mpr (active_selected hi))
    hv (by simpa using hx) D.keep he
  exact ⟨r,mem_singleton.mp hj ▸ hr⟩

lemma marker_one (hi : i ∈ D.selected k X Y)
    (hc : (D.readers (.input i)).card ≤ 1) :
    D.readers (.input i) = {D.marker i} := by
  have hn := a.receives hi
  rw [marker,dite_eq_left hn]
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (min'_mem _ hn))
    (by simpa)).symm

lemma private_one (hi : i ∈ D.selected k X Y) (hr : D.readers (.input i) = {g})
    (hj : j ∈ D.active) (hg : g ∈ D.readers (.input j)) : i = j := by
  by_contra hne
  have hh : g ∈ D.readers (.input i) := by rw [hr];simp
  obtain ⟨b,hb⟩ := a.toRules.two (safe_reader hi hh).clear.mass hh hg
    (fun e => hne (Wire.input.inj e.symm))
  have hm : i ∈ D.solo k := mem_filter.mpr ⟨active_selected hi,affordable hi,g,hb.binary,hr⟩
  have he : D.marker i = g := singleton_injective ((D.solo_spec hm).2.symm.trans hr)
  have hn : i ∉ insert j (D.locks i) := by
    simp [hne,show i ∉ D.locks i from
      fun h => disjoint_left.mp (D.locked_free _) h (active_selected hi)]
  obtain ⟨c,hc⟩ := D.control hb.binary (mem_filter.mp hg).2
  obtain ⟨x,y,px,py,hx,hv,hf⟩ := a.vary _ hi _ hn ((card_insert_le _ _).trans
    (Nat.add_le_add_right (D.lock_cost a.bound (affordable hi)) 1)) (Function.update D.z j c)
  have hz : Fixed x D.z (D.locks i) := by
    intro p hp
    have np : p ≠ j := ne_of_mem_of_not_mem hp
      (fun h => disjoint_left.mp (D.locked_free _) h hj)
    exact (hx p (mem_insert_of_mem hp)).trans (Function.update_of_ne np _ _)
  have ht : x j = c := by simpa using hx j (mem_insert_self _ _)
  obtain ⟨h₁,h₂,h₃⟩ := D.singleton_changeOn px py hm hv hz hf
  rw [he] at h₁ h₂ h₃
  exact h₃ (hc _ _ px py h₁ h₂ ht ((hv j
    (fun h => hne (mem_singleton.mp h).symm)).symm.trans ht))

lemma join (hi : i ∈ D.selected k X Y) (hj : j ∈ D.selected k X Y)
    (hr : D.Twins i g r) (hs : D.Twins j h s) (ne : g ≠ h)
    (hg : q ∈ D.exits g) (hh : q ∈ D.exits h) :
    ∃ b, D.Join k P X Y i j g r h s q b := by
  have hn : i ≠ j := by
    rintro rfl
    exact a.toRules.different hi ⟨hr.first,hs.first,ne⟩ hg hh rfl
  have gs : g ≠ s := by
    intro eq
    subst s
    exact hn (a.unique a.test hi hj hr hs.swap)
  have rh : r ≠ h := by
    intro eq
    subst h
    exact hn (a.unique a.test hi hj hr.swap hs)
  have rs : r ≠ s := by
    intro eq
    subst s
    exact hn (a.unique a.test hi hj hr.swap hs.swap)
  obtain ⟨b,p,hp⟩ := a.pair hi hr
  obtain ⟨c,w,hw⟩ := a.pair hj hs
  obtain ⟨_,h₁⟩ := a.successor hi hr hp hg
  obtain ⟨_,h₂⟩ := a.successor hj hs hw hh
  obtain ⟨e,he⟩ := a.two ((safe_reader hi hr.first).step hg).clear.mass hg hh
    (fun q => ne (Wire.gate.inj q.symm))
  have hbc : b = c := by simpa using h₁.bit h₂
  rw [he.bit h₁] at he
  subst c
  exact ⟨b,a.toRules,hi,hj,hn,hr,hs,ne,gs,rh,rs,⟨_,hp⟩,⟨_,hw⟩,he⟩

end Regular

end Frame

end QGCT.Quantum.Residual
