module

public import QGCT.Cycles.Cylinder

/-!
# Counting conserved tracks for a routed or unrouted boundary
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

def Conserves (D : Network α X) (π : Equiv.Perm X) (S : Set α) (Y : Type*) :=
  ∃ σ : Equiv.Perm (Row D), (∀ i, (labels D π).source S (σ i)=(labels D π).target S i) ∧
    ∃ g : Row D → Y, Function.Surjective g ∧ ∀ i, g (σ i)=g i

theorem Flow.conserves {v : Equiv.Perm X} (h : Flow S D 1 v) (he : ∀ i, π (v i)=i) :
    Conserves D π S X := by
  obtain ⟨z,hz,hl,hstep⟩ := h.schedule
  let e := coordinate D z
  let σ := (e.symm.trans (cylinder D 1)).trans e
  have hs (x : Row D) : σ (e x) = e (cylinder D 1 x) := by simp [σ]
  let g := fun x : Row D => (e.symm x).2
  have hg (x : Row D) : g (e x) = x.2 := by simp [g]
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
      Fin.val_zero,Fin.val_last,hz,hl,he]
    rfl
  · exact fun x => ⟨e (0,x),hg _⟩
  intro i
  obtain ⟨⟨k,x⟩,rfl⟩ := e.surjective i
  rw [hs,hg,hg,cylinder_trivial]

theorem conserve_merged (D : Network α (Option X)) (s : X) (S : Set α) :
    Conserves D (exchange s) S X := by
  let g := fun x : Row D => x.2.getD s
  have he (x : Option X) : (exchange s x).getD s=x.getD s := by
    cases x with
    | none => rw [exchange_none];rfl
    | some x =>
      by_cases h : x=s
      · rw [h,exchange_some];rfl
      rw [exchange_other h]
  refine ⟨cylinder D (exchange s),fun _ => rfl,g,fun x => ⟨(0,some x),rfl⟩,?_⟩
  rintro ⟨i,x⟩
  rw [cylinder_apply]
  unfold g
  split
  · exact he x
  rfl


end Switching

end QGCT.Cycles
