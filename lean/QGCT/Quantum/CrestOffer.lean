module

public import QGCT.Quantum.CrestKeys
public import QGCT.Quantum.CrestCombine

/-!
# Every surviving four-leaf component supplies a new packet
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {x : BitString n} {g h q u v : Fin C.size} {p w : Wire n C.size}
    {b : Bool} {Y Z H : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ}
    {U V : Finset (Fin C.size)} {W : Finset (Fin C.size)} {β : Fin n}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Quad

variable (a : D.Quad k P X (Y ∪ W) T b U V F)

include a

theorem offer (hr : D.Regular k P X Y) (hP : 1 ≤ P) (hh : D.heavy k ⊆ Y)
    (hw : ∀ {w p H T b}, D.OuterWire k X Y H w → Disjoint (Y ∪ W) H →
        T.card ≤ 6 → D.Holds (8*P) T b 28 (fun x => traceAt C x p = traceAt C x w) →
        ∃ v ∉ Y, v ∉ H ∧ D.Promise (8*P) T (fun _ => b) b p v) :
    ∃ β H Z G μ ν, D.Dispatch k (8*P) T {β} H Z (fun _ => b) G μ ν ∧
      Disjoint X (T ∪ {β}) ∧ Disjoint Y (H ∪ Z) := by
  obtain ⟨β,g,h,q,u,e⟩ := a.comparator
  obtain ⟨H,hp,hc,hm,h₁,he⟩ := e.pay
  have hd : Disjoint (Y ∪ W) (insert u H) := disjoint_insert_right.mpr
    ⟨((safe_front (a.direct e.second)).step e.after).clear.free,disjoint_right.mpr
      (fun _ h => (mem_filter.mp (hp h)).2.1)⟩
  have hn : Disjoint Y H := (disjoint_insert_right.mp hd).2.mono_left subset_union_left
  have hu : u ∉ Y := fun h => (disjoint_insert_right.mp hd).1 (mem_union_left _ h)
  have hh' : D.heavy k ⊆ Y ∪ W := hh.trans subset_union_left
  by_cases hf : F.card = 2
  · obtain ⟨p,w,hr',hOuter,hpin⟩ := e.route hr (doubles_sub le_rfl subset_union_left) hP hf
    rw [← he hf] at hOuter
    obtain ⟨v,hy,hv,hpromise⟩ := hw hOuter hd (a.four.le.trans (by decide)) hpin
    have ht : v ≠ u ∧ v ∉ H := by simpa using hv
    have hcost : H.card + ({u,v} : Finset _).card = 16 := by
      rw [card_pair ht.1.symm]
      omega
    obtain ⟨G,hg,hx,_⟩ := e.mint hh' hp hm h₁ ht.2 hcost hr' (Or.inr hpromise)
    exact ⟨_,_,_,_,_,_,hg,hx,disjoint_union_right.mpr
      ⟨hn,disjoint_insert_right.mpr ⟨hu,disjoint_singleton_right.mpr hy⟩⟩⟩
  have hcost : H.card + ({u,u} : Finset _).card = 16 := by
    have := a.min
    have := e.upper
    rw [insert_eq_of_mem (mem_singleton_self _),card_singleton]
    omega
  obtain ⟨_,_,hr'⟩ := e.other_color
  obtain ⟨p,hp'⟩ := e.successor e.hβ e.readers.swap hr' e.after
  rw [Bool.not_not] at hp'
  obtain ⟨G,hg,hx,_⟩ := e.mint hh' hp hm h₁ h₁ hcost hp' (Or.inl rfl)
  exact ⟨_,_,_,_,_,_,hg,hx,disjoint_union_right.mpr
    ⟨hn,disjoint_insert_right.mpr ⟨hu,disjoint_singleton_right.mpr hu⟩⟩⟩

end Quad

end QGCT.Quantum.Residual.Frame
