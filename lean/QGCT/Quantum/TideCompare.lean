module

public import QGCT.Quantum.TideInterior

/-!
# A corrected comparator cannot change first
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k e P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {w : Wire n C.size} {c : Bool}
    {Y H U V B F : Finset (Fin C.size)} {S T R : Finset (Fin n)}

open scoped Classical


namespace PairedCut

variable {J : Finset (D.PairedCut k e)} {a b : D.PairedCut k e}

private theorem swap : ∀ u v b d f g r : Bool,
    Moves u v d f → b = !u → g = (if d = f then b else u) →
    operation r b d = operation r g f := by
  intro u v b d f g r hm hb hg
  by_cases hd : d = f
  · simp [hg,hd]
  obtain ⟨h₁,h₂⟩ := hm hd
  subst d f
  have hv : v = !u := by cases u <;> cases v <;> simp_all
  rw [hg,ite_eq_right hd,hv,hb,merge_comm]

lemma Packed.compare (p : Packed J) (ha : a ∈ J) (px : π x) (py : π y)
    (hx : Fixed x D.z a.pins) (hv : Varies x y (rawSet J)) (he : Earlier J x y q)
    (hb : x a.mate = !x a.pivot) (hc : a.Correct x y) (hq : q ∈ ({a.first,a.second} : Finset _)) :
    sig C q x = sig C q y := by
  have ht : ∃ b, D.Pair q b (.input a.mate) (.gate a.source) := by
    rcases mem_insert.mp hq with rfl|hd
    · exact ⟨_,a.left⟩
    rw [mem_singleton.mp hd]
    exact ⟨_,a.right⟩
  obtain ⟨r,hr⟩ := ht
  have hm := p.moves ha px py hx hv he a.within (exit_lt hr.right)
  have h := screenPins_gate hx (show q ∈ a.region from mem_union_right _ (mem_insert_of_mem hq))
  have hvar : Varies x y D.active := fun i hi => hv _ (fun h => hi (raw_active h))
  rw [hr.equation px h,hr.equation py (D.fixed_other hvar h)]
  exact swap _ _ _ _ _ _ _ hm hb hc

lemma reach (a : D.PairedCut k e) (hj : j ∈ a.labels) (hq : q ∈ D.readers (.input j))
    (ho : q ∉ a.inside) : q = a.outer ∨ q ∈ ({a.first,a.second} : Finset _) :=
  mem_insert.mp ((mem_union.mp (a.inputs hj hq)).resolve_left ho)

end PairedCut

end QGCT.Quantum.Residual.Frame
