module

public import QGCT.Catalog.Deck

/-!
# Building the selector halves and their reserve masks

The positive selector is a gate on the inputs. Its other half is the
complement. A conjunction with any fixed assignment on the reserve
remains rich, so every partial mask can be built inside the library.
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

def half (a : I) (b : Bool) : BooleanFunction m := fun x => decide (F.sel a x = b)

def patch (a : I) (b : Bool) (w : BitString m) (H : Set (Fin m)) : BooleanFunction m :=
  fun x => decide (F.sel a x = b ∧ ∀ u ∈ H, x u = w u)

variable {w : BitString m} {H : Set (Fin m)}

theorem half_iff (a : I) (b : Bool) (x : BitString m) :
    half F a b x = true ↔ F.sel a x = b := decide_eq_true_iff

theorem patch_iff (a : I) (b : Bool) (w : BitString m) (H : Set (Fin m)) (x : BitString m) :
    patch F a b w H x = true ↔ F.sel a x = b ∧ ∀ u ∈ H, x u = w u := decide_eq_true_iff

theorem label_patch (a : I) (b : Bool) (w : BitString m) (hH : H ⊆ F.reserve) :
    Label F a (patch F a b w H) := by
  refine ⟨⟨b,fun x hx => ((patch_iff _ _ _ _ _ _).mp hx).1⟩,Or.inl ?_⟩
  intro z hz c
  obtain ⟨x,hx,he,hy⟩ := F.mix hz b c w
  exact ⟨x,he,(patch_iff _ _ _ _ _ _).mpr ⟨hx,fun u hu => hy u (hH hu)⟩⟩

theorem half_rich (a : I) (b : Bool) : Rich F a (half F a b) := by
  intro z hz c
  obtain ⟨x,hx,he,_⟩ := F.mix hz b c (fun _ => false)
  exact ⟨x,he,(half_iff _ _ _ _).mpr hx⟩

theorem half_ready (h : ClosedInside (allowed F a) A) (b : Bool) : half F a b ∈ A := by
  have ht : half F a true = F.sel a := by funext; simp [half]
  have hp : Label F a (F.sel a) :=
    ⟨⟨true,fun _ hx => hx⟩,Or.inl (ht ▸ half_rich F a true)⟩
  have hu := include_sign F h hp (F.ready a A (h.restrict Set.subset_union_right))
  cases b
  · have he : half F a false = (fun x => !F.sel a x) := by funext; simp [half]
    rw [he]
    exact include_neg F h hp (Next.not hu)
  rwa [ht]

theorem patch_one (h : ClosedInside (allowed F a) A) {u : Fin m} (hu : u ∈ F.reserve)
    (w : BitString m) (b : Bool) : patch F a b w {u} ∈ A := by
  have hh := half_ready F h b
  let t : BitString m := fun _ => true
  have hl := label_patch F a b t (Set.singleton_subset_iff.mpr hu)
  have hp : patch F a b t {u} ∈ A := by
    apply include_sign F h hl
    have he : patch F a b t {u} = (fun x => half F a b x && x u) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [patch_iff,half_iff,t]
    rw [he]
    exact Next.and hh (h.input ⟨u,rfl⟩)
  cases he : w u with
  | true =>
    have heq : patch F a b w {u} = patch F a b t {u} := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [patch_iff,he,t]
    rwa [heq]
  | false =>
    apply include_sign F h (label_patch F a b w (Set.singleton_subset_iff.mpr hu))
    have hn := include_neg F h hl (Next.not hp)
    have heq : patch F a b w {u} = (fun x => half F a b x && !patch F a b t {u} x) := by
      funext x
      unfold patch half
      simp [he,t]
      cases hx : x u <;> simp
    rw [heq]
    exact Next.and hh hn

theorem patch_ready (h : ClosedInside (allowed F a) A) (b : Bool)
    (w : BitString m) (hH : H ⊆ F.reserve) : patch F a b w H ∈ A := by
  suffices ∀ U : Finset (Fin m), (U : Set (Fin m)) ⊆ F.reserve → patch F a b w U ∈ A by
    simpa using this H.toFinset (by simpa)
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _
    have he : patch F a b w (↑(∅ : Finset (Fin m))) = half F a b := by
      funext x
      simp [patch,half]
    rw [he]
    exact half_ready F h b
  | @insert u U _ ih =>
    intro hu
    rw [Finset.coe_insert] at hu ⊢
    apply include_sign F h (label_patch F a b w hu)
    have he : patch F a b w (insert u (U : Set (Fin m))) =
        fun x => patch F a b w {u} x && patch F a b w U x := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [patch_iff,Bool.and_eq_true_iff,Set.forall_mem_insert,Set.forall_mem_singleton]
      tauto
    rw [he]
    exact Next.and (patch_one F h (hu (Set.mem_insert _ _)) w b)
      (ih ((Set.subset_insert _ _).trans hu))

end Deck

end QGCT.Catalog
