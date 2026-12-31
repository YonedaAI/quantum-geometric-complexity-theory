module

public import QGCT.Quantum.RoutingExchange
public import QGCT.Quantum.RoutingSharp

/-!
# What a literal table requires of each addressed tour

Use the table with only the requested bit true to find one tour.
Allow all other entries simultaneously and remove that bit. Any tour
whose changes stay in the table must still take the requested arc.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv Relation

namespace QGCT.Quantum.Routing

variable {m : ℕ} {π ρ : Perm (Fin m)} {a b x y p q : Fin m}

variable {A : Fin m → Fin m → Prop}

open QGCT.Quantum.Switch

/-- Every coordinate of the same input table can be exposed by fixing
the complement. The setting may depend on the requested coordinate. -/
def Table (S : Finset (Fin (m*m))) (f : BooleanFunction (m*m)) :=
  ∀ e ∈ S, ∃ z : BitString (m*m), ∀ x, f (mix S x z) = x e

def relation (S : Finset (Fin (m*m))) (a b : Fin m) := edge a b ∈ S

structure Forced (A : Fin m → Fin m → Prop) (a b : Fin m) (π : Perm (Fin m)) : Prop where
  tour : π.IsCycleOn Set.univ
  step : π a = b
  absent : ∀ p, p ≠ a → ¬ A p (π p)
  needed : ∀ ρ : Perm (Fin m), ρ.IsCycleOn Set.univ →
    (∀ p, ρ p ≠ π p → A p (ρ p)) → ρ a = b

def Programmable (A : Fin m → Fin m → Prop) :=
  ∀ a b, A a b → ∃ π, Forced A a b π

theorem Table.forced {S : Finset (Fin (m*m))}
    (h : Table S (directedHamiltonian m)) : Programmable (relation S) := by
  intro a b he
  change edge a b ∈ S at he
  obtain ⟨z,hz⟩ := h _ he
  let x : BitString (m*m) := fun e => decide (e = edge a b)
  let y : BitString (m*m) := fun e => decide (e ≠ edge a b)
  have hy : directedHamiltonian m (mix S y z) = false := by simp [hz,y]
  obtain ⟨π,hπ,hs⟩ := directedHamiltonian_iff.mp (show
    directedHamiltonian m (mix S x z) = true by simp [hz,x])
  have needed (ρ : Perm (Fin m)) (hρ : ρ.IsCycleOn Set.univ)
      (hc : ∀ p, ρ p ≠ π p → relation S p (ρ p)) : ρ a = b := by
    by_contra ne
    apply Bool.false_ne_true
    rw [← hy]
    refine directedHamiltonian_iff.mpr ⟨ρ,hρ,fun p => ?_⟩
    by_cases hp : edge p (ρ p) ∈ S
    · have hne : edge p (ρ p) ≠ edge a b := by
        intro e
        obtain ⟨rfl,h'⟩ := Prod.mk.inj (finProdFinEquiv.injective e)
        exact ne h'
      simp [mix,hp,y,hne]
    have eq : ρ p = π p := Classical.byContradiction fun hn => hp (hc p hn)
    rw [eq] at hp ⊢
    simpa [mix,hp] using hs p
  refine ⟨π,hπ,needed _ hπ (fun _ h => (h rfl).elim),?_,needed⟩
  intro p hp h
  change edge p (π p) ∈ S at h
  have hh := hs p
  simp [mix,h,x,edge,hp] at hh

lemma Forced.transpose (h : Forced A a b π) : Forced (flip A) b a π⁻¹ := by
  refine ⟨h.tour.inv,π.symm_apply_eq.mpr h.step.symm,?_,?_⟩
  · intro p hp he
    have ne : π.symm p ≠ a := fun eq => hp ((π.symm_apply_eq.mp eq).trans h.step)
    apply h.absent _ ne
    rwa [π.apply_symm_apply]
  intro ρ hr hs
  have eq : ρ.symm a = b := by
    apply h.needed ρ⁻¹ hr.inv
    intro p hp
    change A p (ρ.symm p)
    have hx : ρ (ρ.symm p) ≠ π.symm (ρ.symm p) := by
      rw [ρ.apply_symm_apply]
      exact fun he => hp (π.eq_symm_apply.mp he).symm
    have he : A (ρ (ρ.symm p)) (ρ.symm p) := hs _ hx
    rwa [ρ.apply_symm_apply] at he
  exact (ρ.symm_apply_eq.mp eq).symm

lemma Programmable.transpose (h : Programmable A) : Programmable (flip A) := by
  intro a b he
  obtain ⟨π,hπ⟩ := h b a he
  exact ⟨_,hπ.transpose⟩

end QGCT.Quantum.Routing
