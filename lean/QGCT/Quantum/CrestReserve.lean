module

public import QGCT.Quantum.CrestOffer
public import QGCT.Quantum.SpireSupply

/-!
# Structural restrictions persist under additional exclusions
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {z : BitString n} {g h q u v : Fin C.size}
    {p w : Wire n C.size} {b c : Bool} {Y : Finset (Fin C.size)} {S T : Finset (Fin n)}
    {d e : ℕ} {f : Form (Wire n C.size)} {U V M : Finset (Fin C.size)} {X' : Finset (Fin n)}
    {r s t l : Fin C.size} {B : Finset (Fin C.size)} {Y' : Finset (Fin C.size)} {α : Fin n}

open scoped Classical

lemma Strong.shrink (a : D.Strong k P X Y) (h : D.exhausted P X Y)
    (hx : X ⊆ S) (hy : Y ⊆ U) : D.Strong k P S U := by
  refine ⟨a.toRegular.shrink h hx hy,?_⟩
  intro i j α g r w s t l q u b c p
  have hs : D.selected k S U ⊆ D.selected k X Y := selected_sub hx hy
  have hd : D.frontline k S U ⊆ D.frontline k X Y :=
    biUnion_subset_biUnion_of_subset_left _ (doubles_sub hx hy)
  have hr : D.rest k X Y ⊆ D.rest k S U := sdiff_subset_sdiff le_rfl hd
  let J := p.bottom
  have hb : D.Join k P X Y i j g r w s q b :=
    ⟨a.toRules,hs J.left,hs J.right,J.ne,J.first,J.second,J.gj,J.gs,J.rh,J.rs,
      J.incoming,J.other,J.site⟩
  exact a.open_up ⟨a.toRegular,hb,hs p.upper,p.third,p.entry,p.apex,
    fun v h₁ h₂ => p.private_rest v h₁ (hr h₂),p.last.trans hd⟩

structure Fortified (D : Frame C A π) (k P : ℕ)
    (X : Finset (Fin n)) (Y : Finset (Fin C.size)) : Prop
    extends D.Strong k P X Y where
  wide : D.exhausted (8*P) X Y
  block : D.blocked k ⊆ X
  heavy : D.heavy k ⊆ Y

lemma Fortified.shrink (a : D.Fortified k P X Y)
    (hx : X ⊆ S) (hy : Y ⊆ U) : D.Fortified k P S U :=
  ⟨a.toStrong.shrink (a.wide.restrict (by omega)) hx hy,
    a.wide.mono hx hy,a.block.trans hx,a.heavy.trans hy⟩

structure ClearQuads (D : Frame C A π) (k P : ℕ)
    (X : Finset (Fin n)) (Y : Finset (Fin C.size)) : Prop
    extends D.Fortified k P X Y where
  no_quad : ∀ {T b U V F}, ¬ D.Quad k P X Y T b U V F

lemma clear_reserve (a : D.exhausted (8*P) X Y) (h : D.Cluster k P S T U V z)
    (r : D.Regular k P (X ∪ (S ∪ T)) (Y ∪ (U ∪ V))) :
    ∃ X' Y' d e, D.Supply k P X Y X' Y' d e ∧ D.Fortified k P X' Y' := by
  let B := X ∪ (S ∪ T)
  let C' := Y ∪ (U ∪ V)
  let N := B ∪ D.blocked k
  let M := C' ∪ D.heavy k
  have h₁ : D.exhausted P B C' := (a.restrict (show P ≤ 8*P by omega)).mono subset_union_left subset_union_left
  have h₂ : D.exhausted P N M := h₁.mono subset_union_left subset_union_left
  have h₃ : D.Regular k P N M := r.shrink h₁ subset_union_left subset_union_left
  obtain ⟨A',T',U',V',w,f,m,hp,hs⟩ := h₂.packets h₃ subset_union_right subset_union_right
  have h₄ : D.exhausted (8*P) N M := a.mono
    (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
  refine ⟨_,_,T.card,T'.card,⟨⟨S,T,U,V,z,h,rfl⟩,⟨A',T',U',V',w,f,m,hp,rfl⟩,hs,?_⟩,
    ⟨hs,h₄.mono subset_union_left subset_union_left,subset_union_right.trans subset_union_left,
      subset_union_right.trans subset_union_left⟩⟩
  have he : D.pressure N M ≤ D.pressure B C' + (D.blocked k).card + (D.heavy k).card := by
    have := card_union_le B (D.blocked k)
    have := card_union_le C' (D.heavy k)
    unfold pressure N M
    omega
  have ht : D.pressure B C' ≤ D.pressure X Y + 6*T.card := h.pressure _ _
  exact (hp.pressure N M).trans (by omega)

end QGCT.Quantum.Residual.Frame
