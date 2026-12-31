module

public import QGCT.Quantum.TowerCarrier

/-!
# Allocating independent diagonal flags to a sequence of promises
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Tower

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon Equiv Equiv.Perm

variable {m l : ℕ} {J : Type} {D E X W B F : Finset (Fin m)}
    {p a b u v : Fin m} {S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool} {i j : Fin (m*m)}
    {z x : BitString (m*m)}
    {π : BitString (m*m) → Prop}

open scoped Classical

/-- A disjoint portion of the diagonal, with a bounded number of
vertices assigned to any one of its flags. -/
structure Marks (F : Finset (Fin m)) (l : ℕ) where
  pool : Finset (Fin m)
  inside : pool ⊆ F
  map : Fin m → Fin m
  mem : ∀ v, map v ∈ pool
  cost : ∀ V : Finset (Fin m), (univ.filter fun v => map v ∈ V).card ≤ V.card*l

namespace Marks

variable (R : Marks F l) {A : Device D X p ∅ S read}

def flags (i : Fin (m*m)) := (vertices {i}).image fun v => edge (R.map v) (R.map v)

lemma amount (i : Fin (m*m)) : (R.flags i).card ≤ 2 :=
  card_image_le.trans ((vertices_card _).trans (by simp))

lemma owned (i : Fin (m*m)) : R.flags i ⊆ loops R.pool := by
  intro j hj
  obtain ⟨u,_,rfl⟩ := mem_image.mp hj
  exact mem_image_of_mem _ (R.mem u)

def region (E B : Finset (Fin m)) :=
  E ∪ ((univ.filter fun v => R.map v ∈ E ∪ B) \ B)

lemma card (E B : Finset (Fin m)) :
    (R.region E B).card ≤ E.card + (E.card+B.card)*l :=
  (card_union_le _ _).trans (Nat.add_le_add_left ((card_le_card sdiff_subset).trans
    ((R.cost _).trans (Nat.mul_le_mul_right _ (card_union_le _ _)))) _)

lemma sub : E ⊆ R.region E B := subset_union_left

lemma apart (h : Disjoint E B) : Disjoint (R.region E B) B :=
  disjoint_union_left.mpr ⟨h,sdiff_disjoint⟩

def neutral (v : BitString (m*m)) := mix (loops R.pool) (fun i => !(v i)) v

lemma enabled (v : BitString (m*m)) (s : J) (hi : i ∈ eligible B)
    (hp : Fixed x v (R.flags i))
    (hv : Varies x (packet A W F z s (R.neutral v)) (flexibleSet E B (F \ R.pool))) :
    i ∈ internal (R.region E B) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  have h₁ := internal_iff.mp (mem_inter.mp hi).2
  have h₂ : a ∈ vertices {edge a b} ∧ b ∈ vertices {edge a b} := incident (mem_singleton_self _)
  have he (u) (hu : u ∈ vertices {edge a b}) (hb : u ∈ Bᶜ) : u ∈ R.region E B := by
    apply mem_union_right
    apply mem_sdiff.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_compl.mp hb⟩
    by_contra hn
    let e := edge (R.map u) (R.map u)
    have hu' : e ∈ loops R.pool := mem_image_of_mem _ (R.mem u)
    have ht : e ∈ flexibleSet D W F := mem_union_right _
      (mem_image_of_mem _ (R.inside (R.mem u)))
    have hk : e ∉ flexibleSet E B (F \ R.pool) := by
      simp [e,flexibleSet,internal_iff,off_loop,hn,R.mem]
    have h := hp e (mem_image_of_mem _ hu)
    rw [hv _ hk,pass_packet s ht (fun h => loop_not_arc _ (mem_inter.mp h).2)] at h
    simp [neutral,mix,hu'] at h
  exact internal_iff.mpr ⟨he a h₂.1 h₁.1,he b h₂.2 h₁.2⟩

end Marks

end QGCT.Quantum.Residual.Tower
