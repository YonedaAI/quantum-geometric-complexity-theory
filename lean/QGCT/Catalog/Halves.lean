module

public import QGCT.Catalog.Interval

/-!
# Preparing both sides of one input projection

Split the Boolean cube according to the first bit. The pool contains all
input literals and all functions supported on either side. For any gate
we can form the restrictions of both its output and its negation, staying
inside the pool throughout. Negation swaps the two restrictions.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Halves

variable {A : Pool (m+1)} {f g : BooleanFunction (m+1)} {b : Bool}

def side (m : ℕ) (b : Bool) : Pool (m+1) :=
  {f | ∀ x, f x = true → x 0 = b}

def base (m : ℕ) : Pool (m+1) :=
  (inputs (m+1) ∪ Set.range (fun (i : Fin (m+1)) (x : BitString (m+1)) => !x i)) ∪
    (side m false ∪ side m true)

def mask (b : Bool) : BooleanFunction (m+1) := fun x => decide (x 0 = b)

def cut (b : Bool) (f : BooleanFunction (m+1)) : BooleanFunction (m+1) :=
  fun x => mask b x && f x

theorem side_subset (m : ℕ) (b : Bool) : side m b ⊆ base m := by
  intro f hf
  cases b
  · exact Or.inr (.inl hf)
  exact Or.inr (.inr hf)

theorem cut_mem (b : Bool) (f : BooleanFunction (m+1)) : cut b f ∈ base m :=
  side_subset _ b (fun _ hx => of_decide_eq_true (Bool.and_eq_true_iff.mp hx).1)

theorem neg_input (h : ClosedInside (base m) A) (i : Fin (m+1)) :
    (fun x => !x i) ∈ A :=
  h.step (Or.inl (.inr ⟨i,rfl⟩)) (Next.not (h.input ⟨i,rfl⟩))

theorem has_mask (h : ClosedInside (base m) A) (b : Bool) : mask b ∈ A := by
  cases b
  · rw [show mask false = (fun x : BitString (m+1) => !x 0) from
      funext fun x => by unfold mask; cases x 0 <;> rfl]
    exact neg_input h 0
  rw [show mask true = (fun x : BitString (m+1) => x 0) from
    funext fun x => by unfold mask; cases x 0 <;> rfl]
  exact h.input ⟨0,rfl⟩

theorem cut_and (h : ClosedInside (base m) A) (hf : cut b f ∈ A) (hg : cut b g ∈ A) :
    cut b (fun x => f x && g x) ∈ A := by
  apply h.step (cut_mem _ _)
  have he : (fun x => cut b f x && cut b g x) = cut b (fun x => f x && g x) := by
    funext x
    unfold cut
    cases mask b x <;> simp
  exact he ▸ Next.and hf hg

theorem cut_or (h : ClosedInside (base m) A) (hf : cut b f ∈ A) (hg : cut b g ∈ A) :
    cut b (fun x => f x || g x) ∈ A := by
  apply h.step (cut_mem _ _)
  have he : (fun x => cut b f x || cut b g x) = cut b (fun x => f x || g x) :=
    funext fun x => (Bool.and_or_distrib_left _ _ _).symm
  exact he ▸ Next.or hf hg

def Dual (A : Pool (m+1)) (b : Bool) (f : BooleanFunction (m+1)) :=
  cut b f ∈ A ∧ cut b (fun x => !f x) ∈ A

theorem dual_closed (h : ClosedInside (base m) A) (b : Bool) :
    ClosedInside Set.univ {f | Dual A b f} := by
  constructor
  · rintro _ ⟨i,rfl⟩
    exact ⟨h.step (cut_mem _ _) (Next.and (has_mask h b) (h.input ⟨i,rfl⟩)),
      h.step (cut_mem _ _) (Next.and (has_mask h b) (neg_input h i))⟩
  rintro _ _ ⟨o,v,hv,rfl⟩
  change ∀ i, Dual A b (v i) at hv
  change Dual A b (applyGate o v)
  cases o with
  | const c =>
    have h0 : cut b (fun _ : BitString (m+1) => false) ∈ A := by
      apply h.step (cut_mem _ _)
      rw [show cut b (fun _ : BitString (m+1) => false) = (fun _ => false)
        from funext fun x => by simp [cut]]
      exact ⟨.const false,Fin.elim0,fun i => Fin.elim0 i,rfl⟩
    have h1 : cut b (fun _ : BitString (m+1) => true) ∈ A := by
      rw [show cut b (fun _ : BitString (m+1) => true) = mask b
        from funext fun x => by simp [cut]]
      exact has_mask h b
    cases c
    · exact ⟨h0,h1⟩
    exact ⟨h1,h0⟩
  | not =>
    refine ⟨(hv 0).2,?_⟩
    simpa [applyGate,interpretation] using (hv 0).1
  | and =>
    refine ⟨cut_and h (hv 0).1 (hv 1).1,?_⟩
    simpa [applyGate,interpretation] using cut_or h (hv 0).2 (hv 1).2
  | or =>
    refine ⟨cut_or h (hv 0).1 (hv 1).1,?_⟩
    simpa [applyGate,interpretation] using cut_and h (hv 0).2 (hv 1).2

theorem side_ready (h : ClosedInside (base m) A) (hf : f ∈ side m b) : f ∈ A := by
  have hu : Internal (Set.univ : Pool (m+1)) := (internal_iff _).mpr (by
    rw [universe_cost,Set.ncard_univ,Nat.card_eq_fintype_card]
    simp [BooleanFunction,BitString])
  have hd : Dual A b f := hu.2 _ (dual_closed h b) (Set.mem_univ f)
  have he : cut b f = f := by
    funext x
    cases hx : f x with
    | false => simp [cut,hx]
    | true => simp [cut,mask,hx,hf x hx]
  exact he ▸ hd.1

theorem full (m : ℕ) : FullInterval (base m) := by
  apply (interval_iff _).mpr
  constructor
  · refine ⟨fun _ hi => Or.inl (.inl hi),fun A h => ?_⟩
    rintro f ((hi|⟨i,rfl⟩)|(h₀|h₁))
    · exact h.input hi
    · exact neg_input h i
    · exact side_ready h h₀
    exact side_ready h h₁
  intro f
  have he : (fun x => cut false f x || cut true f x) = f := by
    funext x
    unfold cut mask
    cases x 0 <;> simp
  exact he ▸ Next.or (cut_mem false f) (cut_mem true f)

end Halves

end QGCT.Catalog
