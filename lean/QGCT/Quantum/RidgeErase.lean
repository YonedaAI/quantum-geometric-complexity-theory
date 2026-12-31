module

public import QGCT.Quantum.RidgeSister

/-!
# Pruning the separate arm together with its private leaf
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ} {f : Form (Wire n C.size)}
    {U V L : Finset (Fin C.size)} {r s t l : Fin C.size} {W : Finset (Fin C.size)} {α : Fin n}

open scoped Classical

variable {d' j' : Bool}

variable {F : Finset (Fin C.size)}

namespace Bases

variable (a : D.Bases k P X Y U V q u s v b b)

include a

lemma sister_controls (hr : D.Regular k (8*P) X Y)
    (hp : D.Pair v j' (.gate u) (.gate q)) (hs : D.Arm k X Y U q s b) :
    (D.exits s).card ≤ 2 ∧
    ∀ g ∈ D.exits s, ∃ i ∈ D.doubles k X Y, D.Pair g (!b) (.input i) (.gate s) := by
  obtain ⟨T,ht,hc,hq,hu,hd⟩ := a.sister_forced hs
  obtain ⟨h₁,he⟩ := a.sister_price hr hp hs ht hc hq hu hd
  refine ⟨h₁,?_⟩
  intro g hg
  have hf := a.sister_ends hp hg
  obtain ⟨i,hi,r,h⟩ := front hf
  have hsafe := safe_front hf
  obtain ⟨c,hp'⟩ := a.two hsafe.clear.mass h.first hg (by simp)
  have hn : c ≠ b := by
    intro e
    subst c
    have hfix := hp'.swap.force hr.toRules hu
    obtain ⟨l,hl⟩ := a.exit hsafe.clear
    have hpaid := hr.earn (hsafe.step hl).clear hl hfix (by decide)
    have hne := (mem_sdiff.mp (a.external hf hl)).2
    have hnv : l ≠ v := by
      intro h
      subst l
      have hu : g ≠ u := ne_of_mem_of_not_mem hf (mem_sdiff.mp (a.middle a.hu)).2
      have hq : g ≠ q := ne_of_mem_of_not_mem hf (mem_sdiff.mp (a.middle a.hq)).2
      have hm := feeds hl
      simp [hp.deps,hu,hq] at hm
    have hlt := (exit_lt hg).trans (exit_lt hl)
    apply hne
    apply a.sister_ends hp
    rw [← he]
    exact mem_sdiff.mpr ⟨hpaid,notMem_union.mpr ⟨fun h => hne (marked_front ht h),
      by simp [hnv,hlt.ne',((exit_lt hs.after).trans hlt).ne']⟩⟩
  exact ⟨i,double_of_twins hi h,Bool.eq_not_of_ne hn ▸ hp'⟩

theorem no_sister (hr : D.Regular k (8*P) X Y)
    (hp : D.Pair v j' (.gate u) (.gate q)) (hs : D.Arm k X Y U q s b) : False := by
  obtain ⟨hc,h⟩ := a.sister_controls hr hp hs
  obtain ⟨α,t,l,ht,hα,hl,_,hu⟩ := hs
  let _ : Nonempty (Fin n) := ⟨α⟩
  choose! f hf h₁ using h
  let L := (D.exits s).image f
  have hL : L ⊆ D.doubles k X Y := image_subset_iff.mpr hf
  have hd : D.Driven k (8*P) X Y L (!b) s := by
    refine ⟨hr,hL,?_,?_⟩
    · exact fun _ hg => mem_biUnion.mpr ⟨_,mem_image_of_mem _ hg,(h₁ _ hg).left⟩
    exact fun _ hg => (h₁ _ hg).force hr.toRules (D.raw _ _ (mem_image_of_mem _ hg))
  have hnot : t ∉ D.marks L := by
    intro ht'
    obtain ⟨i,hi,ht'⟩ := mem_biUnion.mp ht'
    obtain ⟨g,hg,e⟩ := mem_image.mp hi
    subst i
    have ne := ((exit_lt hu.left).trans (exit_lt hg)).ne
    exact a.left.prevent a.toBasin hu.swap (.inl (by simp)) (hf _ hg)
      ⟨ht',(h₁ _ hg).left,ne⟩ (Or.inr hu.left) hg
  refine hd.prune (W:={t}) a.wide (a.clear a.hs) (a.middle a.hs)
    (fun _ he => mem_singleton.mp he ▸ ⟨(safe_front (a.direct ht)).clear,
      a.only_exit hα hl hu.left⟩) (disjoint_singleton_right.mpr hnot)
    card_image_le (hc.trans (by decide)) ?_
  rw [card_singleton]
  exact hc

end Bases

end QGCT.Quantum.Residual.Frame
