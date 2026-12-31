module

public import QGCT.Quantum.TokenTour
public import QGCT.BooleanSemantics.Rectangles

/-!
# Exact set intersection on any separated positions

Number the gadget vertices by an arbitrary equivalence. Each position
has two controlling arcs. Keep any family whose two controls land on
opposite sides of the given input partition. The orientation of the
split can differ from position to position.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics

namespace QGCT.Quantum.Token
open Node

variable {m : ℕ} {I P : Type} (g : Node I P ≃ Fin m) (σ : Perm P)

def entry (u v : Node I P) : Fin (m*m) := finProdFinEquiv (g u,g v)

def first (j : I × P) := entry g (port j.2) (c j.1)

def second (j : I × P) := entry g (d j.1) (port (σ j.2))

def Split (D : Finset (Fin (m*m))) (j : I × P) : Prop :=
  ¬ (first g j ∈ D ↔ second g σ j ∈ D)

open Classical in
def matrix (X Y : I → P → Bool) : BitString (m*m) :=
  fun k => decide (Arc σ X Y (g.symm (finProdFinEquiv.symm k).1)
    (g.symm (finProdFinEquiv.symm k).2))

@[simp] theorem matrix_entry (X Y : I → P → Bool) (u v : Node I P) :
    matrix g σ X Y (entry g u v) = true ↔ Arc σ X Y u v := by
  classical
  simp [matrix,entry]

variable [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

theorem matrix_iff (hσ : σ.IsCycleOn Set.univ) (X Y : I → P → Bool) :
    directedHamiltonian m (matrix g σ X Y) = true ↔ ∃ i p, X i p = true ∧ Y i p = true := by
  rw [← tour_iff hσ,directedHamiltonian_iff]
  constructor
  · rintro ⟨ρ,hρ,hr⟩
    refine ⟨_,transfer g.symm hρ,fun v => ?_⟩
    rw [← matrix_entry g]
    simpa [entry] using hr (g v)
  rintro ⟨ρ,hρ,hr⟩
  refine ⟨_,transfer g hρ,fun i => ?_⟩
  obtain ⟨v,rfl⟩ := g.surjective i
  rw [permCongr_apply,symm_apply_apply]
  exact (matrix_entry _ _ _ _ _ _).mpr (hr v)

omit [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] in
private lemma arc_congr {U V X Y : I → P → Bool} {u v : Node I P}
    (hx : ∀ i p, u = port p → v = c i → X i p = U i p)
    (hy : ∀ i p, u = d i → v = port (σ p) → Y i p = V i p)
    (h : Arc σ X Y u v) : Arc σ U V u v := by
  cases h with
  | incoming i p h => exact .incoming i p ((hx _ _ rfl rfl).symm.trans h)
  | outgoing i p h => exact .outgoing i p ((hy _ _ rfl rfl).symm.trans h)
  | link p => exact .link p
  | bc i => exact .bc i
  | cb i => exact .cb i
  | cd i => exact .cd i
  | de i => exact .de i
  | ed i => exact .ed i
  | ef i => exact .ef i
  | fe i => exact .fe i
  | bb i j => exact .bb i j
  | fb i j => exact .fb i j
  | bt i => exact .bt i
  | ft i => exact .ft i
  | tf i => exact .tf i

variable (D : Finset (Fin (m*m)))

def take (Z : I × P → Fin (m*m)) (x y : I → P → Bool) : I → P → Bool :=
  fun i p => if Z (i,p) ∈ D then x i p else y i p

omit [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] in
theorem mixed (x y : I → P → Bool) :
    mix D (matrix g σ x x) (matrix g σ y y) =
      matrix g σ (take D (first g) x y) (take D (second g σ) x y) := by
  funext k
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨u,rfl⟩ := g.surjective a
  obtain ⟨v,rfl⟩ := g.surjective b
  apply Bool.eq_iff_iff.mpr
  change (if entry g u v ∈ D then matrix g σ x x (entry g u v)
    else matrix g σ y y (entry g u v)) = true ↔
      matrix g σ (take D (first g) x y) (take D (second g σ) x y) (entry g u v) = true
  split
  · rename_i h
    rw [matrix_entry,matrix_entry]
    constructor <;> apply arc_congr
    all_goals rintro i p rfl rfl; unfold take; split <;> first | rfl | contradiction
  · rename_i h
    rw [matrix_entry,matrix_entry]
    constructor <;> apply arc_congr
    all_goals rintro i p rfl rfl; unfold take; split <;> first | rfl | contradiction

def word (X : Finset (I × P)) : I → P → Bool := fun i p => decide ((i,p) ∈ X)

def encode (X : Finset (I × P)) := matrix g σ (word X) (word X)

theorem intersection (hσ : σ.IsCycleOn Set.univ)
    {S X Y : Finset (I × P)} (hs : ∀ j ∈ S, Split g σ D j) (hx : X ⊆ S) (hy : Y ⊆ S) :
    directedHamiltonian m (mix D (encode g σ X) (encode g σ Y)) = true ↔ ¬Disjoint X Y := by
  rw [encode,encode,mixed,matrix_iff _ _ hσ,not_disjoint_iff]
  constructor
  · rintro ⟨i,p,h₁,h₂⟩
    have hh : (i,p) ∈ S := by
      unfold take at h₁
      split at h₁
      · exact hx (of_decide_eq_true h₁)
      · exact hy (of_decide_eq_true h₁)
    have h := hs _ hh
    unfold Split at h
    refine ⟨(i,p),?_⟩
    unfold take word at h₁ h₂
    split_ifs at h₁ h₂ <;> simp_all only [decide_eq_true_eq] <;> tauto
  rintro ⟨⟨i,p⟩,h₁,h₂⟩
  exact ⟨i,p,by simp [take,word,h₁,h₂],by simp [take,word,h₁,h₂]⟩

end QGCT.Quantum.Token
