module

public import QGCT.Refinement.Visible

/-!
# Invariance of the release under simultaneous rotation of slots
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Refinement

open QGCT.Transport
variable {I J B C : Type*} [Fintype I]

variable {T : Type*} [Fintype T] [DecidableEq T]
    [DecidableEq B] {W : Submodule ℂ ((T → I) → ℂ)}

def Preserved (W : Submodule ℂ ((T → I) → ℂ)) (e : Equiv.Perm T) :=
  ∀ x ∈ W, (fun y : T → I => x (y ∘ e)) ∈ W

omit [Fintype I] [Fintype T] [DecidableEq T] in
theorem Preserved.sup {U : Submodule ℂ ((T → I) → ℂ)} {e : Equiv.Perm T}
    (hw : Preserved W e) (hu : Preserved U e) : Preserved (W ⊔ U) e := by
  intro x hx
  obtain ⟨v,hv,u,hu',rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,hw _ hv,_,hu _ hu',rfl⟩

omit [Fintype I] [Fintype T] [DecidableEq T] in
theorem Preserved.inf {U : Submodule ℂ ((T → I) → ℂ)} {e : Equiv.Perm T}
    (hw : Preserved W e) (hu : Preserved U e) : Preserved (W ⊓ U) e :=
  fun _ hx => ⟨hw _ hx.1,hu _ hx.2⟩

def Fixed (A : Finset (T → I)) (e : Equiv.Perm T) := ∀ y, y ∘ e ∈ A ↔ y ∈ A

omit [Fintype I] [Fintype T] [DecidableEq T] in
theorem Fixed.silent_ok {A : Finset (T → I)} {e : Equiv.Perm T} (h : Fixed A e) :
    Preserved (silent A) e := fun _ hx y hy => hx _ ((h y).mpr hy)

omit [Fintype I] [DecidableEq T] in
theorem Fixed.sdiff {A D : Finset (T → I)} {e : Equiv.Perm T} (h : Fixed A e) (k : Fixed D e) :
    Fixed (A \ D) e := by
  intro y
  rw [mem_sdiff,h,k,mem_sdiff]

theorem Fixed.compl {A : Finset (T → I)} {e : Equiv.Perm T} (h : Fixed A e) :
    Fixed Aᶜ e := by
  intro y
  rw [mem_compl,h,mem_compl]

theorem loops_fixed (F G : I → B) (e : Equiv.Perm T) :
    Fixed (loops (liftLabels T F) (liftLabels T G)) e := by
  intro y
  rw [in_loops,in_loops]
  constructor
  · intro h
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun h j
  · intro h
    funext i
    exact congrFun h (e i)

theorem rises_fixed (F G : I → J) (π : J → B) (w : J → ℤ) (e : Equiv.Perm T) :
    Fixed (rises T π w F G) e := by
  intro y
  have h := loops_fixed (π ∘ F) (π ∘ G) e y
  have ht (f : I → J) : total T w (f ∘ (y ∘ e)) = total T w (f ∘ y) :=
    Equiv.sum_comp e (fun i => w (f (y i)))
  rw [rises,ascend,mem_filter,mem_filter]
  exact and_congr h (by change total T w (F ∘ (y ∘ e)) < total T w (G ∘ (y ∘ e)) ↔ _
                        rw [ht,ht]; rfl)
end QGCT.Refinement
