module

public import QGCT.Catalog.CrossBase

/-!
# Completing the masked base without extra literals

Maintaining the two polarities of each masked function through a
program proves availability of every side-supported function.
The additional helpers are each a single negation of a side function.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Cross

variable {i j l : Fin m} {A : Pool m} {f g : BooleanFunction m} {b : Bool}

def Both (A : Pool m) (i : Fin m) (b : Bool) (f : BooleanFunction m) :=
  cut i b f ∈ A ∧ cut i b (fun x => !f x) ∈ A

theorem both_closed (h : ClosedInside (base i j) A)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (b : Bool) :
    ClosedInside Set.univ {f | Both A i b f} := by
  constructor
  · rintro _ ⟨u,rfl⟩
    exact ⟨positive h b u,negative h hij hil hjl b u⟩
  rintro _ _ ⟨o,v,hv,rfl⟩
  change ∀ k, Both A i b (v k) at hv
  change Both A i b (applyGate o v)
  cases o with
  | const c =>
    have h0 : cut i b (fun _ => false) ∈ A := by
      apply h.step (cut_mem _ _ _ _)
      rw [show cut i b (fun _ => false) = (fun _ => false) from funext fun x => by simp [cut]]
      exact ⟨.const false,Fin.elim0,fun u => Fin.elim0 u,rfl⟩
    have h1 : cut i b (fun _ => true) ∈ A := by
      rw [show cut i b (fun _ => true) = mask i b from funext fun x => by simp [cut]]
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

theorem ready (h : ClosedInside (base i j) A)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hf : f ∈ side i b) : f ∈ A := by
  have hu : Internal (Set.univ : Pool m) := (internal_iff _).mpr (by
    rw [universe_cost,Set.ncard_univ,Nat.card_eq_fintype_card]
    simp [BooleanFunction,BitString])
  have hd : Both A i b f := hu.2 _ (both_closed h hij hil hjl b) (Set.mem_univ f)
  have he : cut i b f = f := by
    funext x
    cases hx : f x with
    | false => simp [cut,hx]
    | true => simp [cut,mask,hx,hf x hx]
  exact he ▸ hd.1

theorem full (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : FullInterval (base i j) := by
  apply (interval_iff _).mpr
  constructor
  · refine ⟨fun _ hi => Or.inl (Or.inl hi),fun A h => ?_⟩
    rintro f ((hi|h₀|h₁)|he)
    · exact h.input hi
    · exact ready h hij hil hjl h₀
    · exact ready h hij hil hjl h₁
    obtain ⟨b,hb⟩ := he.1
    have hn : (fun x => !f x) ∈ side i (!b) := by
      intro x hx
      by_contra hu
      have hx' : x i = b := by cases huv : x i <;> cases b <;> simp_all
      simp [hb x hx'] at hx
    apply h.step (Or.inr he)
    simpa using Next.not (ready h hij hil hjl hn)
  intro f
  have he : (fun x => cut i false f x || cut i true f x) = f := by
    funext x
    unfold cut mask
    cases x i <;> simp
  exact he ▸ Next.or (cut_mem i j false f) (cut_mem i j true f)

end Cross

end QGCT.Catalog
