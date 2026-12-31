module

public import QGCT.Quantum.PanelDegrees

/-!
# An orientation-independent obstruction

Taking the disjunction with the reversed orientation retains
monotonicity, permutation invariance, diagonal independence and the
requirement that every vertex have positive indegree and outdegree.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Panel

open QGCT.Quantum.Switch

variable {m : ℕ} {x y z : BitString (m*m)} {u v w : Fin m}

def reverse (x : BitString (m*m)) : BitString (m*m) :=
  fun e => x (edge (finProdFinEquiv.symm e).2 (finProdFinEquiv.symm e).1)

@[simp] lemma reverse_edge (x : BitString (m*m)) (v u) :
    reverse x (edge v u) = x (edge u v) := by simp [reverse,edge]

@[simp] lemma reverse_reverse (x : BitString (m*m)) : reverse (reverse x) = x := by
  funext e
  obtain ⟨⟨v,u⟩,rfl⟩ := finProdFinEquiv.surjective e
  exact (reverse_edge _ v u).trans (reverse_edge _ u v)

lemma reverse_neighbors (b : Bool) (v : Fin m) (x) :
    neighbors b v (reverse x) = neighbors (!b) v x := by
  ext u
  cases b <;> simp [arc]

def view (b : Bool) (x : BitString (m*m)) := if b then reverse x else x

def accept (m : ℕ) : BooleanFunction (m*m) :=
  fun x => test m x || test m (reverse x)

theorem accept_reverse (x : BitString (m*m)) : accept m (reverse x) = accept m x := by
  rw [accept,accept,reverse_reverse,Bool.or_comm]

theorem accept_monotone (m) : Monotone (accept m) := by
  intro x y he
  have h₁ := monotone m he
  have h₂ := monotone m (show reverse x ≤ reverse y from fun _ => he _)
  unfold accept
  revert h₁ h₂
  generalize test m x = p
  generalize test m y = q
  generalize test m (reverse x) = r
  generalize test m (reverse y) = s
  decide +revert

theorem accept_diagonal (h : ∀ v u, u ≠ v → x (edge v u) = y (edge v u)) :
    accept m x = accept m y := by
  rw [accept,accept,diagonal h,diagonal (x:=reverse x) (y:=reverse y)]
  intro v u e
  rw [reverse_edge,reverse_edge,h u v e.symm]

theorem accept_invariant (ρ : Equiv.Perm (Fin m)) (x : BitString (m*m)) :
    accept m (x ∘ (Backbone.relabel ρ).symm) = accept m x := by
  have he : reverse (x ∘ (Backbone.relabel ρ).symm) = reverse x ∘ (Backbone.relabel ρ).symm := by
    funext i
    obtain ⟨⟨v,u⟩,rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨v,rfl⟩ := ρ.surjective v
    obtain ⟨u,rfl⟩ := ρ.surjective u
    rw [reverse_edge,Function.comp_apply,Function.comp_apply]
    simp only [edge,← Backbone.relabel_edge,Equiv.symm_apply_apply]
    exact (reverse_edge _ _ _).symm
  rw [accept,accept,he,invariant,invariant]

theorem accept_positive (h : accept m x = true) : positive m x = true := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact (Bool.and_eq_true_iff.mp h).1
  have h' := positive_iff.mp (Bool.and_eq_true_iff.mp h).1
  apply positive_iff.mpr
  intro v
  simpa only [reverse_edge] using (h' v).symm

end QGCT.Quantum.Panel
