module

public import QGCT.Quantum.NonlinearConnected

/-!
# Each dynamically selected root has a connected set of sites
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo
open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

variable {n m : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g q : Fin C.size} {w : Wire n C.size} {x y z : BitString n}

open scoped Classical

variable {J : Type} [Fintype J] {f : BooleanFunction n}
    {r h : ℕ} {x' y' : J → Bool} {S : Finset J}


variable {T : Test f J} {u : Wire n C.size}

variable {p q' : Site C} {A : Finset (Site C)}

def owner (T : Test f J) (C : Circuit signature n 1) (v : Site C) :=
  root T C (source C v)

lemma same_source (h : Closed (venue C) (owner T C) A)
    (e : source C p = source C q') : p ∈ A ↔ q' ∈ A := by
  let w := source C p
  let σ := rotate C w
  have step (t : Site C) (ht : t ∈ copies C w ∧ (p ∈ A ↔ t ∈ A)) :
      σ t ∈ copies C w ∧ (p ∈ A ↔ σ t ∈ A) := by
    have hm : σ t ∈ copies C w := (cyclic C w).apply_mem_iff.mpr ht.1
    have he : σ t = ahead C t := by rw [ahead,copies_iff.mp ht.1]
    have hn : σ t ∈ (venue C).near t := he.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
    have eq : owner T C (σ t) = owner T C t := by simp [owner,he]
    exact ⟨hm,ht.2.trans (h.same hn eq).symm⟩
  have hx : p ∈ copies C w := copies_iff.mpr rfl
  have hy : q' ∈ copies C w := copies_iff.mpr e.symm
  exact (CompleteCrossing.propagate (fun t => t ∈ copies C w ∧ (p ∈ A ↔ t ∈ A))
    step ⟨hx,Iff.rfl⟩ ((cyclic C w).2 hx hy)).2

lemma same_parent (h : Closed (venue C) (owner T C) A) (e : Parent C u w)
    (hr : root T C w = root T C u) : Sum.inl w ∈ A ↔ Sum.inl u ∈ A := by
  obtain ⟨g,rfl,a,rfl⟩ := e
  let t : Site C := .inr ⟨g,a⟩
  have hn : Sum.inl (Wire.gate g) ∈ (venue C).near t :=
    clique (ports_iff.mpr rfl) (ports_iff.mpr rfl)
  exact (h.same hn hr).trans (same_source h rfl)

lemma same_root (h : Closed (venue C) (owner T C) A) (w : Wire n C.size) :
    Sum.inl w ∈ A ↔ Sum.inl (root T C w) ∈ A := by
  by_cases e : Attaches T C w
  · rw [root_step e]
    exact (same_parent h e.choose_spec.1 (root_step e)).trans (same_root h e.choose)
  rw [root_stop e]
termination_by w.rank
decreasing_by exact e.choose_spec.1.rank

theorem owner_clustered (T : Test f J) (C : Circuit signature n 1) :
    Clustered (venue C) (owner T C) := by
  apply Connected.clustered
  intro A h p q he
  have aux (v : Site C) : v ∈ A ↔ Sum.inl (owner T C v) ∈ A :=
    (same_source (p:=v) (q':=.inl (source C v)) h rfl).trans (same_root h _)
  rw [aux p,aux q,he]


end QGCT.Quantum.Nonlinear
