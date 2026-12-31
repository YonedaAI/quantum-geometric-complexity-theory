module

public import QGCT.Cycles.Transfer

/-!
# A single residual exchange adds at most one unit of rank
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}
variable {D : Network α X} {π : Equiv.Perm X}

theorem Flow.conserves_of_map {v : Equiv.Perm X} (h : Flow S D 1 v)
    (f : X → Y) (hf : Function.Surjective f) (he : ∀ x, f (π (v x))=f x) :
    Conserves D π S Y := by
  obtain ⟨z,hz,hl,hstep⟩ := h.schedule
  let e := coordinate D z
  let σ := (e.symm.trans (cylinder D (π*v))).trans e
  have hs (x : Row D) : σ (e x) = e (cylinder D (π*v) x) := by simp [σ]
  let g := fun x : Row D => f (e.symm x).2
  have hg (x : Row D) : g (e x) = f x.2 := by simp [g]
  refine ⟨σ,?_,g,?_,?_⟩
  · intro i
    obtain ⟨⟨k,x⟩,rfl⟩ := e.surjective i
    rw [hs,target_eq]
    unfold e
    by_cases hk : k.val<D.length
    · rw [cylinder_step D _ k.val hk,coordinate_apply,coordinate_apply,
        cylinder_step D _ k.val hk,source_tag,source_tag]
      exact congrArg (fun u => (((⟨k.val+1,by omega⟩:Fin (D.length+1)),u.1),u.2))
        (hstep k.val hk x).symm
    have hh : k=Fin.last D.length := Fin.ext (by rw [Fin.val_last];omega)
    rw [hh,cylinder_last,coordinate_apply,coordinate_apply,cylinder_last,
      Fin.val_zero,Fin.val_last,hz,hl]
    rfl
  · intro y
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨e (0,x),hg _⟩
  intro i
  obtain ⟨⟨k,x⟩,rfl⟩ := e.surjective i
  rw [hs,hg,hg,cylinder_apply]
  simp only
  split
  · exact he x
  rfl

variable [Fintype X] [DecidableEq X] {v : Equiv.Perm X}

theorem Flow.full (h : Flow S D 1 v) (he : ∀ x, π (v x)=x) (K : Type*) [Field K] :
    D.length*Fintype.card X ∈ ranks K (labels D π) S := by
  obtain ⟨r,hr,he⟩ := (h.conserves he).upper K
  rw [Nat.add_mul,one_mul] at he
  rwa [le_antisymm (compulsory hr) (Nat.le_of_add_le_add_right he)]

theorem Flow.one_exchange (h : Flow S D 1 v) (s t : X)
    (he : ∀ x, π (v x)=Equiv.swap s t x) (K : Type*) [Field K] :
    ∃ r ∈ ranks K (labels D π) S, r ≤ D.length*Fintype.card X+1 := by
  by_cases ht : t=s
  · subst t
    exact ⟨_,h.full (π:=π) (fun x => by rw [he,Equiv.swap_self]; rfl) K,by omega⟩
  let f : X → {x // x ≠ s} := fun x => if hx : x ≠ s then ⟨x,hx⟩ else ⟨t,ht⟩
  have hf : Function.Surjective f := fun x => ⟨x.val,by simp [f,x.property]⟩
  have hi (x) : f (π (v x))=f x := by
    rw [he,Equiv.swap_apply_def]
    split_ifs with h1 h2
    · simp [f,h1,ht]
    · simp [f,h2,ht]
    rfl
  obtain ⟨r,hr,he⟩ := (h.conserves_of_map f hf hi).upper K
  have hc : Fintype.card {x // x ≠ s}=Fintype.card X-1 := by
    rw [Fintype.card_subtype_compl (·=s)]
    simp
  rw [hc,Nat.add_mul,one_mul] at he
  exact ⟨r,hr,by omega⟩

end Switching

end QGCT.Cycles
