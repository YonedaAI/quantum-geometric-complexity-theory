module

public import QGCT.Catalog.Interval

/-!
# Two independent partitions for disjoint full intervals

Cut at a bit i and keep every function supported in one i-half.
Besides the inputs the only other helpers are complements of these
cuts whose zero sets meet both j-halves. A third coordinate will
permit all masked negative literals without any shared helpers.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Cross

variable {i j l : Fin m} {A : Pool m} {f g : BooleanFunction m} {b : Bool}

def side (i : Fin m) (b : Bool) : Pool m :=
  {f | ∀ x, f x = true → x i = b}

def extra (i j : Fin m) : Pool m :=
  {f | (∃ b, ∀ x : BitString m, x i = b → f x = true) ∧
    ∀ c, ∃ x : BitString m, x j = c ∧ f x = false}

def base (i j : Fin m) : Pool m :=
  inputs m ∪ (side i false ∪ side i true) ∪ extra i j

def mask (i : Fin m) (b : Bool) : BooleanFunction m := fun x => decide (x i = b)

def cut (i : Fin m) (b : Bool) (f : BooleanFunction m) : BooleanFunction m :=
  fun x => mask i b x && f x

theorem side_subset : side i b ⊆ base i j := by
  intro f hf
  cases b
  · exact Or.inl (Or.inr (Or.inl hf))
  exact Or.inl (Or.inr (Or.inr hf))

theorem cut_mem (i j : Fin m) (b : Bool) (f : BooleanFunction m) : cut i b f ∈ base i j :=
  side_subset (b := b) (fun _ hx => of_decide_eq_true (Bool.and_eq_true_iff.mp hx).1)

theorem mask_mem (i j : Fin m) (b : Bool) : mask i b ∈ base i j :=
  side_subset (b := b) (fun _ hx => of_decide_eq_true hx)

theorem has_mask (h : ClosedInside (base i j) A) (b : Bool) : mask i b ∈ A := by
  cases b
  · apply h.step (mask_mem i j false)
    have he : mask i false = (fun x => !x i) := by funext x; simp [mask]
    rw [he]
    exact Next.not (h.input ⟨i,rfl⟩)
  have he : mask i true = (fun x => x i) := by funext x; simp [mask]
  rw [he]
  exact h.input ⟨i,rfl⟩

theorem cut_and (h : ClosedInside (base i j) A) (hf : cut i b f ∈ A) (hg : cut i b g ∈ A) :
    cut i b (fun x => f x && g x) ∈ A := by
  apply h.step (cut_mem _ _ _ _)
  have he : (fun x => cut i b f x && cut i b g x) = cut i b (fun x => f x && g x) := by
    funext x
    unfold cut
    cases mask i b x <;> simp
  exact he ▸ Next.and hf hg

theorem cut_or (h : ClosedInside (base i j) A) (hf : cut i b f ∈ A) (hg : cut i b g ∈ A) :
    cut i b (fun x => f x || g x) ∈ A := by
  apply h.step (cut_mem _ _ _ _)
  have he : (fun x => cut i b f x || cut i b g x) = cut i b (fun x => f x || g x) :=
    funext fun x => (Bool.and_or_distrib_left _ _ _).symm
  exact he ▸ Next.or hf hg

theorem positive (h : ClosedInside (base i j) A) (b : Bool) (u : Fin m) :
    cut i b (fun x => x u) ∈ A :=
  h.step (cut_mem _ _ _ _) (Next.and (has_mask h b) (h.input ⟨u,rfl⟩))

/-- The complement of a masked function is an allowed helper when
the masked function takes value true on both j-halves. -/
theorem cut_neg (h : ClosedInside (base i j) A) (hf : cut i b f ∈ A)
    (ht : ∀ c, ∃ x : BitString m, x i = b ∧ x j = c ∧ f x = true) :
    cut i b (fun x => !f x) ∈ A := by
  have he : (fun x => !cut i b f x) ∈ extra i j := by
    constructor
    · refine ⟨!b,fun x hx => ?_⟩
      simp [cut,mask,hx]
    intro c
    obtain ⟨x,hx,hj,hf'⟩ := ht c
    exact ⟨x,hj,by simp [cut,mask,hx,hf']⟩
  have ha := h.step (Or.inr he) (Next.not hf)
  have hu : cut i b (fun x => !f x) =
      fun x => mask i b x && !cut i b f x := by
    funext x
    unfold cut
    cases mask i b x <;> simp
  apply h.step (cut_mem _ _ _ _)
  rw [hu]
  exact Next.and (has_mask h _) ha

theorem rows (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (b c d : Bool) :
    ∃ x : BitString m, x i = b ∧ x j = c ∧ x l = d :=
  ⟨fun u => if u = i then b else if u = j then c else d, by simp,
    by simp [hij.symm],by simp [hil.symm,hjl.symm]⟩

theorem negative (h : ClosedInside (base i j) A)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (b : Bool) (u : Fin m) :
    cut i b (fun x => !x u) ∈ A := by
  have hpos := positive h b l
  have hneg := cut_neg h hpos (fun c => rows hij hil hjl b c true)
  have hr := positive h b u
  have h₁ := cut_neg h (cut_or h hr hpos) (by
    intro c
    obtain ⟨x,hx,hj,hl⟩ := rows hij hil hjl b c true
    exact ⟨x,hx,hj,by simp [hl]⟩)
  have h₂ := cut_neg h (cut_or h hr hneg) (by
    intro c
    obtain ⟨x,hx,hj,hl⟩ := rows hij hil hjl b c false
    exact ⟨x,hx,hj,by simp [hl]⟩)
  have he : (fun x : BitString m => (!(x u || x l)) || (!(x u || !x l))) =
      fun x => !x u := by
    funext x
    cases x l <;> simp
  exact he ▸ cut_or h h₁ h₂

end Cross

end QGCT.Catalog
