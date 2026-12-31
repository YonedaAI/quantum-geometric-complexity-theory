module

public import QGCT.Return.Lap

/-!
# Every conserved track accounts for one entire cycle
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Cslib Matrix QGCT.GeometricComplexity QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
open QGCT.Cycles QGCT.Cycles.Switching
variable {I X α : Type*} [Fintype I] [DecidableEq I]
variable {A : Matrix I I ℂ} {n : ℕ}

open scoped Fin.CommRing
variable [Fintype X] {D : Network α X} {π : Equiv.Perm X} {S : Set α}

theorem regular (σ : Equiv.Perm (Row D)) (g : Row D → X)
    (hs : ∀ i, (labels D π).source S (σ i) = (labels D π).target S i)
    (hg : Function.Surjective g) (hi : ∀ i, g (σ i) = g i) :
    σ^(D.length+1) = 1 := by
  let f : Row D → Row D := fun i => (i.1,g i)
  have hx (i : Row D) : (σ i).1 = i.1 + 1 := by
    have hh : (σ i).1 = finRotate _ i.1 := congrArg (fun z => z.1.1) (hs i)
    exact hh.trans (finRotate_apply i.1)
  have he (i : Row D) (j : ℕ) :
      f ((σ^j) i) = (i.1 + (j : Fin (D.length+1)),g i) := by
    induction j with
    | zero => simp [f]
    | succ j ih =>
      have h1 := congrArg Prod.fst ih
      have h2 := congrArg Prod.snd ih
      dsimp only [f] at h1 h2
      rw [pow_succ',Equiv.Perm.mul_apply,Nat.cast_succ,← add_assoc]
      exact Prod.ext ((hx _).trans (congrArg (·+1) h1)) ((hi _).trans h2)
  have inj : Function.Injective f := by
    apply Finite.injective_iff_surjective.mpr
    rintro ⟨k,x⟩
    obtain ⟨i,rfl⟩ := hg x
    refine ⟨(σ^(k-i.1).val) i,?_⟩
    have hv : ((k-i.1).val : Fin (D.length+1)) = k-i.1 := by
      apply Fin.ext
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (Fin.isLt _)]
    rw [he,hv,add_sub_cancel]
  apply Equiv.ext
  intro i
  apply inj
  rw [he,Fin.natCast_eq_zero.mpr (dvd_refl (D.length+1)),add_zero]
  rfl

variable [DecidableEq X]

theorem supported {σ : Equiv.Perm (Row D)}
    (hs : ∀ i, (labels D π).source S (σ i) = (labels D π).target S i) :
    LabelSupport ((labels D π).source S) ((labels D π).target S) (basisPerm ℂ σ.symm).val := by
  intro y x hx
  have hy : y=σ.symm x := by
    by_contra hn
    exact hx (by simp [hn])
  rw [hy,← hs,Equiv.apply_symm_apply]

theorem periodic_of_conserved (h : Conserves D π S X) :
    ∃ U : GL (Row D) ℂ,
      LabelSupport ((labels D π).source S) ((labels D π).target S) U.val ∧
      U.val^(D.length+1) = 1 := by
  obtain ⟨σ,hs,g,hg,hi⟩ := h
  exact ⟨_,supported hs,perm_clock σ (regular σ g hs hg hi)⟩
end QGCT.Return
