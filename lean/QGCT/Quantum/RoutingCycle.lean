module

public import QGCT.Quantum.ArcResilience

/-!
# Joining directed paths by exchanging two unassigned tails

A permutation closes a collection of vertex-disjoint paths by
provisional arcs from the free tails to their own starts. Exchanging
two such arcs joins the paths, leaving all other assignments unchanged.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv Relation

namespace QGCT.Quantum.Routing

variable {U : Type} [DecidableEq U] {π : Perm U} {R D : Finset U} {a b x y : U}

/-- Reachability using just the assigned outgoing arcs. -/
def Walk (π : Perm U) (R : Finset U) :=
  ReflTransGen (fun x y => x ∉ R ∧ π x = y)

structure Paths (π : Perm U) (R : Finset U) : Prop where
  cover : ∀ a, ∃ x ∈ R, Walk π R a x
  closes : ∀ x ∈ R, Walk π R (π x) x

omit [DecidableEq U] in
lemma Walk.same (h : Walk π R a b) : π.SameCycle a b := by
  induction h with
  | refl => exact Perm.SameCycle.rfl
  | tail _ h ih =>
    obtain ⟨_,rfl⟩ := h
    exact ih.apply_right

def connect (π : Perm U) (x y : U) := (Equiv.swap x y).trans π

@[simp] lemma at_start (π : Perm U) (x y) : connect π x y x = π y := by simp [connect]
@[simp] lemma at_end (π : Perm U) (x y) : connect π x y y = π x := by simp [connect]

lemma unchanged (hx : x ∈ R) (hy : y ∈ R) (ha : a ∉ R) :
    connect π x y a = π a := by
  have h₁ := (ne_of_mem_of_not_mem hx ha).symm
  have h₂ := (ne_of_mem_of_not_mem hy ha).symm
  simp [connect,swap_apply_of_ne_of_ne h₁ h₂]

lemma Walk.preserve (h : Walk π R a b) (hx : x ∈ R) (hy : y ∈ R) :
    Walk (connect π x y) (R.erase x) a b := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h ih =>
    obtain ⟨hn,rfl⟩ := h
    exact ReflTransGen.tail ih ⟨fun h => hn (mem_of_mem_erase h),unchanged hx hy hn⟩

lemma Paths.merge (h : Paths π R) (hx : x ∈ R) (hy : y ∈ R) (ne : x ≠ y) :
    Paths (connect π x y) (R.erase x) := by
  have ht : Walk (connect π x y) (R.erase x) x y :=
    ReflTransGen.head ⟨notMem_erase _ _,at_start _ _ _⟩ ((h.closes y hy).preserve hx hy)
  constructor
  · intro a
    obtain ⟨z,hz,he⟩ := h.cover a
    by_cases he' : z = x
    · subst z
      exact ⟨y,mem_erase.mpr ⟨ne.symm,hy⟩,ReflTransGen.trans (he.preserve hx hy) ht⟩
    exact ⟨z,mem_erase.mpr ⟨he',hz⟩,he.preserve hx hy⟩
  intro z hz
  obtain ⟨hzx,hz⟩ := mem_erase.mp hz
  by_cases hzy : z = y
  · subst z
    rw [at_end]
    exact ReflTransGen.trans ((h.closes x hx).preserve hx hy) ht
  rw [show connect π x y z = π z by simp [connect,swap_apply_of_ne_of_ne hzx hzy]]
  exact (h.closes z hz).preserve hx hy

omit [DecidableEq U] in
lemma start (U : Type) [Fintype U] : Paths (Equiv.refl U) univ :=
  ⟨fun a => ⟨a,mem_univ _,ReflTransGen.refl⟩,fun _ _ => ReflTransGen.refl⟩

theorem Paths.complete (h : Paths π R) (hr : R.Nonempty) :
    ∃ ρ : Perm U, ρ.IsCycleOn Set.univ ∧ ∀ a ∉ R, ρ a = π a := by
  induction R using Finset.strongInductionOn generalizing π with
  | _ R ih =>
    by_cases he : R.card = 1
    · obtain ⟨x,rfl⟩ := card_eq_one.mp he
      have hall (a) : π.SameCycle a x := by
        obtain ⟨y,hy,hp⟩ := h.cover a
        exact (mem_singleton.mp hy) ▸ hp.same
      exact ⟨π,⟨π.bijective.bijOn_univ,fun a _ b _ => (hall a).trans (hall b).symm⟩,fun _ _ => rfl⟩
    have := card_pos.mpr hr
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < R.card by omega)
    obtain ⟨ρ,hρ,hs⟩ := ih (R.erase x) (erase_ssubset hx) (h.merge hx hy ne)
      ⟨y,mem_erase.mpr ⟨ne.symm,hy⟩⟩
    exact ⟨ρ,hρ,fun a ha => (hs _ (fun h => ha (mem_of_mem_erase h))).trans (unchanged hx hy ha)⟩

end QGCT.Quantum.Routing
