module

public import QGCT.Catalog.DeckMasks

/-!
# Separating two rows on the same selector half

To exclude a row w when a differing coordinate is outside the reserve,
condition the selector half on the owner's reserve code and then on
one raw coordinate. The reserve coordinates fixed on this temporary
support are exactly its owner's code, so this intermediate cannot be
shared with any other owner.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Deck

variable {I : Type} {A B : Pool m}

variable (F : Frame m I) {a z : I} {b : Bool} {f g : BooleanFunction m}

variable {x w : BitString m} {u : Fin m}

theorem code_fixed (hw : F.sel a w = b) (hu : u ∉ F.reserve) :
    fixed F (patch F a b w (insert u (F.code a))) = F.code a := by
  apply Set.Subset.antisymm
  · rintro i ⟨hi,d,hd⟩
    by_contra hn
    let v : BitString m := fun r => if r = i then !w r else w r
    have he : F.sel a v = F.sel a w := F.stable a v w
      (fun r hr => by simp [v,show r ≠ i by rintro rfl; exact hr hi])
    have hv : patch F a b w (insert u (F.code a)) v = true := by
      apply (patch_iff _ _ _ _ _ _).mpr
      refine ⟨he.trans hw,?_⟩
      rintro r (rfl|hr)
      · simp [v,show r ≠ i by rintro rfl; exact hu hi]
      simp [v,show r ≠ i by rintro rfl; exact hn hr]
    have hw' : patch F a b w (insert u (F.code a)) w = true :=
      (patch_iff _ _ _ _ _ _).mpr ⟨hw,fun _ _ => rfl⟩
    have hx := (hd v hv).trans (hd w hw').symm
    simp [v] at hx
  intro i hi
  exact ⟨F.reserved a hi,w i,fun y hy =>
    ((patch_iff _ _ _ _ _ _).mp hy).2 i (Or.inr hi)⟩

theorem code_label (hw : F.sel a w = b) (hu : u ∉ F.reserve) :
    Label F a (patch F a b w (insert u (F.code a))) :=
  ⟨⟨b,fun _ hx => ((patch_iff _ _ _ _ _ _).mp hx).1⟩,Or.inr (code_fixed F hw hu)⟩

theorem exclude (h : ClosedInside (allowed F a) A) (hw : F.sel a w = b) (hu : u ∉ F.reserve) :
    (fun y => !patch F a b w (insert u (F.code a)) y) ∈ A := by
  have hm := patch_ready F h b w (F.reserved a)
  have hl := code_label F hw hu
  apply include_neg F h hl
  cases he : w u with
  | true =>
    have hx : patch F a b w (insert u (F.code a)) =
        fun y => patch F a b w (F.code a) y && y u := by
      funext y
      apply Bool.eq_iff_iff.mpr
      simp only [patch_iff,Bool.and_eq_true_iff,Set.forall_mem_insert,he]
      tauto
    apply Next.not
    apply include_sign F h hl
    rw [hx]
    exact Next.and hm (h.input ⟨u,rfl⟩)
  | false =>
    have hx : (fun y => !patch F a b w (insert u (F.code a)) y) =
        fun y => (!patch F a b w (F.code a) y) || y u := by
      funext y
      unfold patch
      simp only [Set.forall_mem_insert,he]
      cases hy : y u <;> simp
    rw [hx]
    exact Next.or (include_neg F h (label_patch F a b w (F.reserved a)) (Next.not hm))
      (h.input ⟨u,rfl⟩)

def exceptAt (a : I) (b : Bool) (w : BitString m) (u : Fin m) : BooleanFunction m :=
  fun y => half F a b y && !patch F a b w (insert u (F.code a)) y

theorem exceptAt_true (hx : F.sel a x = b) (hr : ∃ r ∈ insert u (F.code a), x r ≠ w r) :
    exceptAt F a b w u x = true := by
  obtain ⟨r,h₁,h₂⟩ := hr
  apply Bool.and_eq_true_iff.mpr
  refine ⟨(half_iff _ _ _ _).mpr hx,?_⟩
  have hn : ¬ patch F a b w (insert u (F.code a)) x = true :=
    fun ht => h₂ (((patch_iff _ _ _ _ _ _).mp ht).2 r h₁)
  simpa using hn

theorem exceptAt_half (a : I) (b : Bool) (w : BitString m) (u : Fin m) :
    Half F a b (exceptAt F a b w u) :=
  fun _ hy => (half_iff _ _ _ _).mp (Bool.and_eq_true_iff.mp hy).1

theorem exceptAt_rich (a : I) (b : Bool) (w : BitString m) (u : Fin m) :
    Rich F a (exceptAt F a b w u) := by
  intro z hz c
  obtain ⟨r,hr⟩ := F.active a
  obtain ⟨x,hx,hz',he⟩ := F.mix hz b c (fun t => !w t)
  exact ⟨x,hz',exceptAt_true F hx ⟨r,Or.inr hr,by rw [he r (F.reserved a hr)]; simp⟩⟩

theorem separator (h : ClosedInside (allowed F a) A)
    (hx : F.sel a x = b) (hw : F.sel a w = b) (hd : x ≠ w) :
    ∃ g ∈ A, Half F a b g ∧ Rich F a g ∧ g x = true ∧ g w = false := by
  obtain ⟨u,hu⟩ := Function.ne_iff.mp hd
  by_cases hr : u ∈ F.reserve
  · refine ⟨_,patch_one F h hr x b,?_,?_,?_,?_⟩
    · exact fun _ hz => ((patch_iff _ _ _ _ _ _).mp hz).1
    · intro z hz c
      obtain ⟨y,hy,he,ht⟩ := F.mix hz b c x
      exact ⟨y,he,(patch_iff _ _ _ _ _ _).mpr ⟨hy,by simpa using ht u hr⟩⟩
    · exact (patch_iff _ _ _ _ _ _).mpr ⟨hx,fun _ _ => rfl⟩
    simp [patch,hu.symm]
  have hh := exceptAt_half F a b w u
  have ht := exceptAt_rich F a b w u
  refine ⟨exceptAt F a b w u,include_sign F h ⟨⟨b,hh⟩,Or.inl ht⟩
    (Next.and (half_ready F h b) (exclude F h hw hr)),hh,ht,
    exceptAt_true F hx ⟨u,Or.inl rfl,hu⟩,?_⟩
  simp [exceptAt,patch,hw]

end Deck

end QGCT.Catalog
