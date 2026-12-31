module

public import QGCT.Quantum.OutletSweep

/-!
# Changing shared controls while protecting all earlier live values
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

open QGCT.Quantum.Surplus (logic logic_force)
open QGCT.Quantum.Escape (required first both ordered)

variable {n k t K : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
  {π : BitString n → Prop} {R : Frame C A π} {i j l : Fin n} {g h r p q : Fin C.size}
  {x y z : BitString n} {P B : Finset (Fin C.size)} {w : Wire n C.size}

open scoped Classical

namespace Prepared

variable (D : R.Prepared i P B)

lemma shared_mem (hj : D.shared j) : j ∈ D.labels := by
  obtain ⟨g,hg,_,_,_,rfl,_⟩ := hj
  exact D.labelled hg

structure Inputs (z x y : BitString n) : Prop where
  low : x i = D.reverse
  high : y i = !D.reverse
  same : ∀ j, j ≠ i → ¬D.shared j → x j = y j
  outside : ∀ j ∉ D.labels, x j = z j
  fixed : ∀ g ∈ B, ¬D.shared (D.label g) → x (D.label g) = D.bit g

def start (z : BitString n) (j : Fin n) :=
  if e : ∃ g ∈ B, D.label g = j then D.bit e.choose else z j

lemma start_inputs (z : BitString n) :
    D.Inputs z (Function.update (D.start z) i D.reverse) (Function.update (D.start z) i (!D.reverse)) := by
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


lemma agree (x : BitString n) (j : Fin n) (hj : j ∈ D.labels) (u : Bool) (k : ℕ)
    (he : ∀ r : Fin C.size, r.val < k → r ∈ R.readers (.input j) →
      D.gate r (Function.update x j u) = D.gate r x)
    (r : Fin C.size) (hr : r.val < k) :
    D.gate r (Function.update x j u) = D.gate r x := by
  by_cases e : r ∈ R.readers (.input j)
  · exact he _ hr e
  have earlier (t : Fin C.size) (ht : t < r) :
      D.gate t (Function.update x j u) = D.gate t x :=
    agree x j hj u k he t (by omega)
  apply D.unchanged
  · exact fun _ hn => Function.update_of_ne (ne_of_mem_of_not_mem hj hn).symm u x
  · exact fun _ h l => (l (earlier _ h)).elim
  · exact fun t h => Function.update_of_ne (show t ≠ j from fun v => e (v ▸ h)) u x
  exact fun _ h => earlier _ (exit_lt h)
termination_by r.val
decreasing_by omega

lemma keep (hu : D.upto x y k) {x' y' : BitString n}
    (hi : x' i = x i) (hj : y' i = y i)
    (hx : ∀ r : Fin C.size, r.val < k → D.gate r x' = D.gate r x)
    (hy : ∀ r : Fin C.size, r.val < k → D.gate r y' = D.gate r y) : D.upto x' y' k := by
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

end Prepared

end Frame
end QGCT.Quantum.Residual
