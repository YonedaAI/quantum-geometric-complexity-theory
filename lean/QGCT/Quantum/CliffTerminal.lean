module

public import QGCT.Quantum.CliffAbsorb

/-!
# Every remaining terminal has three users and a repeated control
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i : Fin n} {g h q u v : Fin C.size} {b : Bool} {Y : Finset (Fin C.size)}
    {S T : Finset (Fin n)} {d e : ℕ} {U V L M : Finset (Fin C.size)} {r t : Fin C.size}
    {B : Finset (Fin C.size)} {W : Finset (Fin C.size)} {F : Finset (Fin C.size)}

open scoped Classical

theorem Bent.impossible (a : D.Bent k P X Y T U V F v q u g h) : False := by
  obtain ⟨S,b,L,M,B,W,hs,hg⟩ := a.tones a.hg
  have d : D.Elbow k P X Y T U V F v q u g h S b L M B W := ⟨a,hs,hg⟩
  obtain ⟨i,hi,hp⟩ := d.bypass_bit
  have hf := d.fourth hi hp
  obtain ⟨r,hr⟩ := twins_of_double (hs.selected hi) hp.left
  have hx := (mem_sdiff.mp (hs.selected hi)).1
  obtain ⟨_,hq⟩ := a.other hx hr hp
  obtain ⟨t,ht⟩ := a.exit (safe_reader hx hr.second).clear
  rw [hs.grade.receipt hx hr.swap ht (hq.force hs.grade (D.raw _ _ (mem_singleton_self i)))] at hf
  have hd := front_of_twins hx hr.swap
  have hn : v ≠ r := fun e => a.below_clear (e ▸ a.last) hd
  have hm : v ≠ g := fun e => disjoint_left.mp a.disjoint a.hg (e ▸ a.last)
  have e : v = t :=
    mem_singleton.mp ((mem_insert.mp ((mem_insert.mp hf).resolve_left hn)).resolve_left hm)
  subst t
  have hu := (mem_union.mp (a.prior a.last ht)).resolve_right (fun e => a.below_clear e hd)
  exact hr.ne (a.unique_leaf i (hs.selected hi) _ a.hg _ hu hr.first hr.second)

lemma Six.tip (a : D.Six k P X Y T U V F)
    (hr : D.Regular k (8*P) X Y) (hk : 100 ≤ k) (hP : 1 ≤ P)
    (hex : D.ExcludesUniform k P X Y) :
    ∃ v ∈ V, D.Tip k P X Y T U V F v ∧ F = D.exits v ∧ F.card = 3 := by
  obtain ⟨g,hg⟩ := card_pos.mp (by rw [a.six];decide : 0 < U.card)
  obtain ⟨S,b,L,M,B,W,h,hg⟩ := a.tones hg
  have hs := h.small hr hk hP hex (h.touched _ (mem_union_left _ hg))
  have hn : V.Nonempty := card_pos.mp (by rw [a.five];decide)
  let v := V.max' hn
  have hv : v ∈ V := max'_mem _ _
  have t : D.Tip k P X Y T U V F v := ⟨a,hv,fun _ e => le_max' _ _ e,hs⟩
  have h₂ : (D.exits v).card ≠ 2 := by
    intro e
    obtain ⟨_,_,_,_,d⟩ := t.bend e
    exact d.impossible
  have := card_le_card t.top
  have := t.capacity
  exact ⟨v,hv,t,(eq_of_subset_of_card_le t.top (by omega)).symm,by omega⟩

end QGCT.Quantum.Residual.Frame
