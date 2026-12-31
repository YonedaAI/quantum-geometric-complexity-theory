module

public import QGCT.Quantum.ScatterCost

/-!
# The exact common hypotheses of the two lower-bound methods

Both predicates pass these simultaneous conditions. Full relabeling
symmetry belongs to the first obstruction in PanelBarrier. It is not
assumed here, since the permutation tests use named coordinates.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv

namespace QGCT.Quantum.Scatter

open QGCT.Quantum.Switch QGCT.Quantum.Shield

variable {m : ℕ} {D T : Finset (Fin (m*m))} {u v : Fin m} {i j : Fin 20}

open QGCT.Quantum.Panel QGCT.Quantum.Scope

variable {f : BooleanFunction (m*m)} {x y : BitString (m*m)}

/-- A common set of graph, projection, restriction and all-cut tests. -/
structure Tests (f : BooleanFunction (m*m)) : Prop where
  monotone : Monotone f
  reverse : ∀ x, f (Panel.reverse x) = f x
  ignore : ∀ x y, (∀ v u, u ≠ v → x (edge v u) = y (edge v u)) → f x = f y
  positive : ∀ x, f x = true → Panel.positive m x = true
  project : ∀ (S : Finset (Fin m)) (i j l : Fin (m*m)), i ∈ arcInputs m →
    j ∈ arcInputs m → l ∈ arcInputs m → i ≠ j → Apart i j l →
    i ∈ internal S → j ∈ internal S → l ∈ internal S → 2*(S.card+9) ≤ m →
      ∃ z : BitString (m*m), ∀ x, f (splice S x z) = ((x i && x l) || x j)
  protectedRows : ∀ T z k, 2*(vertices (m:=m) T).card+12*k+30 ≤ m →
    Panels (fun x => f (mix T z x)) (free T) k
  intersection : ∀ D : Finset (Fin (m*m)), ∃ n, Token.small D ≤ 31*n ∧
    ∃ E : Finset (Fin n) → BitString (m*m), ∀ X Y,
      f (mix D (E X) (E Y)) = true ↔ ¬Disjoint X Y

theorem tests_of (hm : 22 ≤ m) (hp : Projections f) (hc : AllCuts f) : Tests f where
  monotone := hp.monotone
  reverse := hp.reverse
  ignore := hp.ignore
  positive := hp.positive
  project := fun S i j l hi hj hl _ _ hxi hxj hxl ht =>
    hp.project S i j l hi hj hl hxi hxj hxl (by omega)
  protectedRows := fun T z k h => hp.protectedRows T z k (by omega)
  intersection := fun D => by
    obtain ⟨n,hn,h⟩ := hc D
    exact ⟨n,by omega,h⟩

lemma cycle_extension (e : Embeds x y (Equiv.refl _)) (hm : 2 ≤ m)
    (h : directedHamiltonian m x = true) :
    directedHamiltonian m y = true ∧ positive m x = true := by
  have hn : (Set.univ : Set (Fin m)).Nontrivial :=
    ⟨⟨0,by omega⟩,Set.mem_univ _,⟨1,by omega⟩,Set.mem_univ _,
      fun he => Nat.zero_ne_one (congrArg Fin.val he)⟩
  obtain ⟨ρ,hρ,hx⟩ := directedHamiltonian_iff.mp h
  have ne (v) := hρ.apply_ne hn (Set.mem_univ v)
  refine ⟨directedHamiltonian_iff.mpr ⟨ρ,hρ,fun v => e _ _ (ne v) (hx v)⟩,positive_iff.mpr ?_⟩
  intro v
  obtain ⟨u,rfl⟩ := ρ.surjective v
  exact ⟨⟨_,ne _,hx _⟩,⟨u,(ne u).symm,hx u⟩⟩

lemma cycle_reverse (h : directedHamiltonian m x = true) :
    directedHamiltonian m (reverse x) = true := by
  obtain ⟨ρ,hρ,hx⟩ := directedHamiltonian_iff.mp h
  refine directedHamiltonian_iff.mpr ⟨ρ⁻¹,hρ.inv,fun v => ?_⟩
  change reverse x (edge v (ρ.symm v)) = true
  rw [reverse_edge]
  simpa only [edge,Equiv.apply_symm_apply] using hx (ρ.symm v)

theorem hamiltonian (hm : 32 ≤ m) : Tests (directedHamiltonian m) where
  monotone := by
    intro x y h
    have e : Embeds x y (Equiv.refl _) := by
      intro v u _ hu
      have he := h (edge v u)
      rw [hu] at he
      exact le_antisymm (by simp) he
    cases he : directedHamiltonian m x with
    | true => exact (cycle_extension e (by omega) he).1.symm.le
    | false => simp
  reverse := fun x => Bool.eq_iff_iff.mpr ⟨fun h => by simpa using cycle_reverse h,cycle_reverse⟩
  ignore := fun x y h => Bool.eq_iff_iff.mpr
    ⟨fun he => (cycle_extension (y:=y) (fun v u e h' => (h v u e).symm.trans h') (by omega) he).1,
      fun he => (cycle_extension (y:=x) (fun v u e h' => (h v u e).trans h') (by omega) he).1⟩
  positive := fun x h => (cycle_extension (y:=x) (fun _ _ _ h' => h') (by omega) h).2
  project := fun _ _ _ _ => Shield.project
  protectedRows := fun _ _ _ => Shield.restricted _ _
  intersection := fun D => Token.embeds D hm

end QGCT.Quantum.Scatter
