module

public import QGCT.Quantum.CrestExclude

/-!
# The chamber coefficient and the enlarged local contexts
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

section

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i : Fin n} {z : BitString n}
    {g h q u : Fin C.size} {w : Wire n C.size} {b : Bool} {Y : Finset (Fin C.size)}
    {S T : Finset (Fin n)} {d : ℕ} {U V : Finset (Fin C.size)} {B : Finset (Fin C.size)} {τ : ℕ}

open scoped Classical

theorem Escapes.crest (a : D.Escapes k P X Y τ) (b : D.ClearQuads k P X Y)
    (hr : D.Regular k (8*P) X Y) :
    19*(D.selected k X Y).card ≤ 5*D.live.card + 14*(D.singles k X Y).card +
      7*(D.heavy k).card + 5*(D.rim k X Y τ).card + 5 := by
  have h₁ := a.leaves
  have h₂ := a.outer
  have h₃ := a.crest_chamber b hr
  have h₄ := a.double_count
  have h₅ : (D.doubles k X Y).card + (D.singles k X Y).card =
      (D.selected k X Y).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h₆ : (D.exterior k X Y τ).card + (D.chamber k X Y τ).card =
      (D.rest k X Y).card := card_sdiff_add_card_eq_card (D.chamber_sub _ _ _ _)
  have h₇ : (D.trapped k X Y τ).card + (D.leaving k X Y τ).card =
      (D.frontline k X Y).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h₈ : (D.rest k X Y).card + (D.frontline k X Y).card =
      D.live.card := card_sdiff_add_card_eq_card (D.front_sub _ _ _)
  omega

end

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon QGCT.Quantum.Residual.Tower

variable {m k K P d : ℕ} {C : Circuit signature (m*m) 1}
    {i : Fin (m*m)} {S T X : Finset (Fin (m*m))} {g h : Fin C.size}
    {B F : Finset (Fin m)}
    {π : BitString (m*m) → Prop}
    {Y U V : Finset (Fin C.size)}

open scoped Classical

variable {A : Finset (Fin (m*m))} {D G : Frame C A π}

lemma ClearQuads.broad (a : G.ClearQuads k P X Y)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (h : Projects π B d) (ha : G.active ⊆ eligible B)
    (hd : 2*(k*(8*P))+2 ≤ d) :
    G.Regular k (8*P) X Y := by
  refine ⟨⟨a.standard,a.aligned,fun g => (a.bound g).trans (by omega),a.wide.full⟩,
    Or.inr (a.wide.separated a.toRegular.independent),a.test,?_⟩
  intro i hi Q hn hs z
  obtain ⟨w,hw⟩ := pin_table h (ha (active_selected hi)) (T:=insert i Q)
    (mem_insert_self _ _) ((card_insert_le _ _).trans (by omega))
  let u (b : Bool) := Function.update z i b
  have he (b : Bool) : directedHamiltonian m (mix (insert i Q) (u b) w) = b :=
    (hw _).2.trans (by simp [u])
  refine ⟨_,_,(hw (u false)).1,(hw (u true)).1,?_,?_,G.out_change hc (by rw [he,he];decide)⟩
  · intro q hq
    simp [mix,u,hq,ne_of_mem_of_not_mem hq hn]
  intro q hq
  simp [mix,u,notMem_singleton.mp hq]

end QGCT.Quantum.Residual.Frame
