module

public import QGCT.Catalog.DeckCodes

/-!
# From row separation to full access on rich targets

Within one selector half, join row separators to exclude one unwanted
point. Intersect these sets to obtain the whole prescribed support.
Every intermediate union or intersection used here is rich, so the
computation stays inside the owner's library.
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

variable [Nontrivial I]

theorem purge (h : ClosedInside (allowed F a) A) (hf : Half F a b f) (hr : Rich F a f)
    {w : BitString m} (hw : F.sel a w = b) (hw' : f w = false) :
    ∃ g ∈ A, f ≤ g ∧ g w = false := by
  let D := {g : BooleanFunction m | g ∈ A ∧ Half F a b g ∧ Rich F a g ∧ g w = false}
  have hex (x : BitString m) (hx : f x = true) : ∃ g ∈ D, g x = true := by
    obtain ⟨g,hg,hh,ht,hx',hw''⟩ := separator F h (hf x hx) hw
      (show x ≠ w by rintro rfl; simp [hw'] at hx)
    exact ⟨g,⟨hg,hh,ht,hw''⟩,hx'⟩
  have hn : D.Nonempty := by
    obtain ⟨z,hz⟩ := exists_ne a
    obtain ⟨x,_,hx⟩ := hr z hz.symm false
    obtain ⟨g,hg,_⟩ := hex x hx
    exact ⟨g,hg⟩
  obtain ⟨g,⟨hg,hg',hr',hwg⟩,hmax⟩ := D.toFinite.exists_maximal hn
  refine ⟨g,hg,fun x => Bool.le_iff_imp.mpr (fun hx => ?_),hwg⟩
  obtain ⟨u,⟨hu,hu',_,hwu⟩,hxu⟩ := hex x hx
  let v := fun y => g y || u y
  have hv : Half F a b v :=
    fun y hy => (Bool.or_eq_true_iff.mp hy).elim (hg' y) (hu' y)
  have ht : Rich F a v := rich_mono F hr' (fun y hy => by simp [v,hy])
  have hm : v ∈ D :=
    ⟨include_sign F h ⟨⟨b,hv⟩,Or.inl ht⟩ (Next.or hg hu),hv,ht,by simp [v,hwg,hwu]⟩
  have hvg : g ≤ v := fun y => Bool.le_iff_imp.mpr (fun hy => by simp [v,hy])
  exact Bool.le_iff_imp.mp (hmax hm hvg x) (by simp [v,hxu])

theorem access (h : ClosedInside (allowed F a) A) (hf : Half F a b f) (hr : Rich F a f) :
    f ∈ A := by
  let D := {g : BooleanFunction m | g ∈ A ∧ Half F a b g ∧ f ≤ g}
  have hn : D.Nonempty := ⟨_,half_ready F h b,fun x => (half_iff _ _ _ _).mp,
    fun x => Bool.le_iff_imp.mpr (fun hx => (half_iff _ _ _ _).mpr (hf x hx))⟩
  obtain ⟨g,⟨hg,hg',hfg⟩,hmin⟩ := D.toFinite.exists_minimal hn
  have he : g ≤ f := by
    intro w
    apply Bool.le_iff_imp.mpr
    intro hw
    cases he : f w with
    | true => rfl
    | false =>
      obtain ⟨u,hu,hfu,hwu⟩ := purge F h hf hr (hg' w hw) he
      let v := fun x => g x && u x
      have hvg : v ≤ g := fun x => Bool.le_iff_imp.mpr (fun hx => (Bool.and_eq_true_iff.mp hx).1)
      have hfv : f ≤ v := fun x => Bool.le_iff_imp.mpr (fun hx => Bool.and_eq_true_iff.mpr
        ⟨Bool.le_iff_imp.mp (hfg x) hx,Bool.le_iff_imp.mp (hfu x) hx⟩)
      have hv : Half F a b v := fun x hx => hg' x (Bool.le_iff_imp.mp (hvg x) hx)
      have ht : Rich F a v := rich_mono F hr (fun x => Bool.le_iff_imp.mp (hfv x))
      have hm : v ∈ D := ⟨include_sign F h ⟨⟨b,hv⟩,Or.inl ht⟩ (Next.and hg hu),hv,hfv⟩
      have hx := Bool.le_iff_imp.mp (hmin hm hvg w) hw
      simp [v,hwu] at hx
  exact (le_antisymm he hfg) ▸ hg

/-- Every combination of two different selectors occurs on true rows. -/
def Spread (f : BooleanFunction m) :=
  ∀ a z : I, a ≠ z → ∀ b c : Bool,
    ∃ x : BitString m, F.sel a x = b ∧ F.sel z x = c ∧ f x = true

def piece (a : I) (b : Bool) (f : BooleanFunction m) : BooleanFunction m :=
  fun x => half F a b x && f x

omit [Nontrivial I] in
theorem piece_half (a : I) (b : Bool) (f : BooleanFunction m) :
    Half F a b (piece F a b f) :=
  fun _ hx => (half_iff _ _ _ _).mp (Bool.and_eq_true_iff.mp hx).1

omit [Nontrivial I] in
theorem piece_rich (a : I) (b : Bool) (hs : Spread F f) : Rich F a (piece F a b f) := by
  intro z hz c
  obtain ⟨x,hx,he,ht⟩ := hs a z hz b c
  exact ⟨x,he,Bool.and_eq_true_iff.mpr ⟨(half_iff _ _ _ _).mpr hx,ht⟩⟩

theorem piece_ready (h : ClosedInside (allowed F a) A) (hs : Spread F f) (b : Bool) :
    piece F a b f ∈ A := access F h (piece_half _ _ _ _) (piece_rich F a b hs)

theorem piece_neg (h : ClosedInside (allowed F a) A) (hs : Spread F f) (b : Bool) :
    (fun x => !piece F a b f x) ∈ A :=
  include_neg F h ⟨⟨b,piece_half _ _ _ _⟩,Or.inl (piece_rich F a b hs)⟩
    (Next.not (piece_ready F h hs _))

theorem combine (h : ClosedInside (allowed F a) A)
    (hs : Spread F f ∨ Spread F (fun x => !f x)) : Next A f := by
  rcases hs with hs|hs
  · have he : (fun x => piece F a false f x || piece F a true f x) = f := by
      funext x
      unfold piece half
      cases F.sel a x <;> simp
    exact he ▸ Next.or (piece_ready F h hs false) (piece_ready F h hs true)
  have he : (fun x =>
      (!piece F a false (fun y => !f y) x) && (!piece F a true (fun y => !f y) x)) = f := by
    funext x
    unfold piece half
    cases F.sel a x <;> simp
  exact he ▸ Next.and (piece_neg F h hs false) (piece_neg F h hs true)

end Deck

end QGCT.Catalog
