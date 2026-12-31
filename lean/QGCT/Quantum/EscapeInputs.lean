module

public import QGCT.Quantum.EscapeBarrier

/-!
# Filling the controls and preserving previous gate values

Unshared boundary controls stay at their controlling value throughout. A shared control may be changed again if all its earlier readers retain their values.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Escape

variable {n k : ℕ} {C : Circuit signature n 1} {i j l : Fin n} {g h r p q : Fin C.size}
  {x y z : BitString n} {P B : Finset (Fin C.size)} {w : Wire n C.size}

open scoped Classical

namespace Barrier

variable (D : Barrier C i P B)

def labels := insert i (B.image D.label)

lemma labelled (hg : g ∈ B) : D.label g ∈ D.labels :=
  mem_insert_of_mem (mem_image_of_mem _ hg)

lemma shared_mem (hj : D.shared j) : j ∈ D.labels := by
  obtain ⟨g,hg,_,_,_,rfl,_⟩ := hj
  exact D.labelled hg

structure Inputs (z x y : BitString n) : Prop where
  low : x i = false
  high : y i = true
  same : ∀ j, j ≠ i → ¬D.shared j → x j = y j
  outside : ∀ j ∉ D.labels, x j = z j
  fixed : ∀ g ∈ B, ¬D.shared (D.label g) → x (D.label g) = bit C g

def start (z : BitString n) (j : Fin n) :=
  if e : ∃ g ∈ B, D.label g = j then bit C e.choose else z j

lemma start_inputs (z : BitString n) :
    D.Inputs z (Function.update (D.start z) i false) (Function.update (D.start z) i true) := by
  refine ⟨by simp,by simp,fun j ne _ => by simp [ne],?_,?_⟩
  · intro j hj
    have ne : j ≠ i := ne_of_mem_of_not_mem (mem_insert_self i (B.image D.label)) hj |>.symm
    have he : ¬∃ g ∈ B, D.label g = j :=
      fun h => hj (mem_insert_of_mem (mem_image.mpr h))
    simp [ne,start,he]
  intro g hg hs
  have h : ∃ r ∈ B, D.label r = D.label g := ⟨g,hg,rfl⟩
  have e : h.choose = g := by
    by_contra hn
    exact hs ⟨h.choose,h.choose_spec.1,g,hg,hn,h.choose_spec.2,rfl⟩
  rw [Function.update_of_ne (D.not_target hg),start,dite_eq_left h,e]

lemma change (hz : D.Inputs z x y) (hg : g ∈ B) (hs : D.shared (D.label g)) (u v : Bool) :
    D.Inputs z (Function.update x (D.label g) u) (Function.update y (D.label g) v) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [(D.not_target hg).symm] using hz.low
  · simpa [(D.not_target hg).symm] using hz.high
  · intro j ne hn
    have h : j ≠ D.label g := fun e => hn (e.symm ▸ hs)
    simpa [h] using hz.same _ ne hn
  · intro j hj
    have h := (ne_of_mem_of_not_mem (D.labelled hg) hj).symm
    simpa [h] using hz.outside _ hj
  intro r hr hn
  have h : D.label r ≠ D.label g := fun e => hn (e.symm ▸ hs)
  simpa [h] using hz.fixed _ hr hn

lemma agree (x : BitString n) (j : Fin n) (u : Bool) (k : ℕ)
    (he : ∀ r : Fin C.size, r.val < k → Reads C j r →
      sig C r (Function.update x j u) = sig C r x)
    (r : Fin C.size) (hr : r.val < k) :
    sig C r (Function.update x j u) = sig C r x := by
  by_cases e : Reads C j r
  · exact he _ hr e
  apply congr_gate
  intro w hw
  cases w with
  | input t =>
    have ne : t ≠ j := fun h => e (h ▸ hw)
    exact Function.update_of_ne ne u x
  | gate t =>
    have ht := before hw
    exact agree x j u k he t (by omega)
termination_by r.val
decreasing_by omega

lemma keep (hu : D.upto x y k) {x' y' : BitString n}
    (hi : x' i = x i) (hj : y' i = y i)
    (hx : ∀ r : Fin C.size, r.val < k → sig C r x' = sig C r x)
    (hy : ∀ r : Fin C.size, r.val < k → sig C r y' = sig C r y) : D.upto x' y' k := by
  intro r hr
  have hu' := hu _ hr
  refine ⟨fun hp => ?_,fun hn => ?_,fun hb q hq ne e => ?_⟩
  · rw [hx _ hr,hy _ hr]
    exact hu'.1 hp
  · rw [hx _ hr,hy _ hr]
    exact hu'.2.1 hn
  rw [hx _ hr,D.preserve hb hi (fun j l => hx j (Nat.lt_trans l hr)),
    D.preserve hb hj (fun j l => hy j (Nat.lt_trans l hr))]
  exact hu'.2.2 hb q hq ne e

end Barrier

end QGCT.Quantum.Escape
