module

public import QGCT.Quantum.CliffElbow

/-!
# Counting the opposite branch at a split terminal
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {g h q u v : Fin C.size} {b : Bool} {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {e : ℕ}
    {U V L M : Finset (Fin C.size)} {r t : Fin C.size} {B : Finset (Fin C.size)}
    {W : Finset (Fin C.size)} {F : Finset (Fin C.size)}

open scoped Classical

namespace Elbow

variable (a : D.Elbow k P X Y T U V F v q u g h S b L M B W)

include a

lemma alt (hr : r ∈ V \ M) (ht : t ∈ F) (he : t ∈ D.exits r) : t ∈ W :=
  (mem_union.mp (a.colors.other.after _ (mem_union_right _ hr) he)).resolve_right
    (notMem_union.mpr ⟨a.outside_inputs ht,fun e => a.below_clear e (a.fresh ht)⟩)

lemma right_color : u ∈ M := by
  by_contra hn
  have hop := (a.colors.other.tight a.remaining a.price ⟨_,a.crossing⟩).1
  apply a.distinct_color (B:=F) (b:=!(!b)) _ a.paired
  intro t ht
  obtain ⟨r,hr,he⟩ := a.from_inside ht
  apply a.colors.other.opposite hop
  apply a.alt _ ht he
  rcases a.identity hr ht he with eq|eq
  · exact eq.symm ▸ mem_sdiff.mpr ⟨a.right,hn⟩
  exact eq.symm ▸ a.terminal_color

lemma one_exit : B.card = 1 := by
  have hh : h ∈ B := (mem_union.mp
    (a.colors.after _ (mem_union_right _ a.right_color) a.outside)).resolve_right
    (notMem_union.mpr ⟨a.outside_inputs a.hh,fun e => a.below_clear e (a.fresh a.hh)⟩)
  have hs : B ⊆ F \ D.exits v := by
    intro r hr
    obtain ⟨q,hq,he⟩ := a.colors.direct_use _ hr
    exact a.from_earlier (a.colors.sites hq) (fun e => (mem_sdiff.mp a.terminal_color).2
      (e ▸ hq)) he (a.colors.outer hr)
  exact le_antisymm ((card_le_card hs).trans a.outside_bound) (card_pos.mpr ⟨_,hh⟩)

lemma price_eq : 2*S.card = M.card+3 := by
  have := (a.colors.joint a.present a.remaining).2.1
  have := a.three
  have := card_sdiff_add_card_eq_card a.colors.chosen
  have := card_pos.mpr a.remaining
  have := a.size
  have := a.colors.spare a.present (by omega)
  have := a.one_exit
  omega

end Elbow

end QGCT.Quantum.Residual.Frame
