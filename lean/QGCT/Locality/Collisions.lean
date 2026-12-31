module

public import QGCT.Locality.Programs
public import CslibFrontier.Probability.BitString.LinearHash.Collisions

/-!
# Repairing exactly the points of nonsingleton fibers
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Locality

variable {n m k : ℕ}

def pairs (H : BitString n → BitString m) (R : Finset (BitString n)) :=
  R.offDiag.filter fun p => H p.1 = H p.2

def residue (H : BitString n → BitString m) (R : Finset (BitString n)) :=
  (pairs H R).image Prod.fst

variable {R : Finset (BitString n)} {H : BitString n → BitString m}

theorem repeated {x y} (hx : x ∈ R) (hy : y ∈ R) (hne : x ≠ y)
    (he : H x = H y) : x ∈ residue H R :=
  mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hne⟩,he⟩,rfl⟩

theorem none_repeated (h : (residue H R).card ≤ 0) : Set.InjOn H ↑R := by
  intro x hx y hy he
  exact by_contra fun hn => (card_pos.mpr ⟨x,repeated hx hy hn he⟩).not_ge h

theorem descend (f : BooleanFunction n)
    (h : ∀ x ∈ R, ∀ y ∈ R, H x = H y → f x = f y) :
    ∃ g : BooleanFunction m, ∀ x ∈ R, g (H x) = f x := by
  let g : BooleanFunction m := fun v =>
    if hp : ∃ x ∈ R, H x = v then f (Classical.choose hp) else false
  refine ⟨g,fun x hx => ?_⟩
  have hp : ∃ y ∈ R, H y = H x := ⟨x,hx,rfl⟩
  unfold g
  rw [dite_eq_left hp]
  exact h _ (Classical.choose_spec hp).1 _ hx (Classical.choose_spec hp).2

theorem restore {C : Code n} (hc : C.Full (residue H R)) :
    ((Code.lookup H).add C).Full R := by
  intro f
  obtain ⟨u,hu,he⟩ := hc f
  have hh : ∀ x ∈ R, ∀ y ∈ R, H x = H y → plus f u x = plus f u y := by
    intro x hx y hy ht
    by_cases hn : x = y
    · rw [hn]
    simp [plus,he x (repeated hx hy hn ht),he y (repeated hy hx (Ne.symm hn) ht.symm)]
  obtain ⟨v,hv⟩ := descend (plus f u) hh
  refine ⟨_,⟨v ∘ H,⟨v,rfl⟩,u,hu,rfl⟩,fun x hx => ?_⟩
  change (v (H x) ^^ u x) = f x
  rw [hv x hx]
  exact congrFun (cancel f u) x

theorem lift {C : Code m} (hh : Set.InjOn H ↑R) (hc : C.Full (R.image H)) :
    (Code.pull H C).Full R := by
  intro f
  obtain ⟨g,hg⟩ := descend (R := R) (H := H) f (fun _ hx _ hy he => congrArg f (hh hx hy he))
  obtain ⟨v,hv,he⟩ := hc g
  exact ⟨v ∘ H,⟨v,hv,rfl⟩,fun x hx => (he _ (mem_image_of_mem _ hx)).trans (hg x hx)⟩

end QGCT.Locality
