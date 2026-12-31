module

public import QGCT.Return.Conserved
public import QGCT.Return.Character

/-!
# A minimizer can always be chosen to close in at most two laps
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

variable [Fintype X] [DecidableEq X] {S : Set α}

abbrev lap (D : Network α X) (t : X) := (bridge D t).length + 1
abbrev Sites (D : Network α X) (t : X) := Row (bridge D t)

def Permitted (D : Network α X) (s t : X) (S : Set α) (U : GL (Sites D t) ℂ) :=
  LabelSupport ((program D s t).source S) ((program D s t).target S) U.val

theorem exchanges (D : Network α (Option X)) (s : X) :
    ∃ σ : Equiv.Perm (Row D),
      (∀ i, (labels D (exchange s)).source S (σ i)=(labels D (exchange s)).target S i) ∧
      σ ^ ((D.length+1)+(D.length+1)) = 1 ∧
      (basisMap ℂ σ.symm - 1).rank + Fintype.card X ≤ Fintype.card (Row D) := by
  let g := fun x : Row D => x.2.getD s
  have hg : Function.Surjective g := fun x => ⟨(0,some x),rfl⟩
  have he (x : Option X) : (exchange s x).getD s=x.getD s := by
    cases x with
    | none => rw [exchange_none];rfl
    | some x =>
      by_cases h : x=s
      · rw [h,exchange_some];rfl
      rw [exchange_other h]
  let σ := cylinder D (exchange s)
  have hi (a : Row D) : g (σ a) = g a := by
    obtain ⟨i,x⟩ := a
    unfold σ
    rw [cylinder_apply]
    unfold g
    split
    · exact he x
    rfl
  refine ⟨σ,fun _ => rfl,closes D (exchange s) (exchange_involutive s),?_⟩
  exact rank_le_of_conserved _ g hg (fun i => by
    simpa only [Equiv.apply_symm_apply] using (hi (σ.symm i)).symm)

theorem permutation_optimum (D : Network α X) (s t : X) (S : Set α) :
    ∃ τ : Equiv.Perm (Sites D t),
      let U := basisPerm ℂ τ
      Permitted D s t S U ∧
      U.val^(lap D t + lap D t) = 1 ∧
      (U.val - 1).rank = base D + if t∈reach S D {s} then 0 else 1 := by
  have hb : base D = (bridge D t).length*Fintype.card (Option X) := by simp [base]
  have hn := bridge_minimum D s t ℂ S
  have hc : Fintype.card (Sites D t) = base D + Fintype.card (Option X) := by
    rw [hb]
    simp only [Sites,Row,Fintype.card_prod,Fintype.card_fin,Nat.add_mul,one_mul]
  unfold Sites at hc
  by_cases h : t ∈ reach S D {s}
  · obtain ⟨σ,hs,g,hg,hi⟩ := (bridge_route h).conserves (exchange_involutive s)
    have hu := supported hs
    have hp := perm_clock σ (regular σ g hs hg hi)
    refine ⟨σ.symm,hu,?_,?_⟩
    · rw [pow_add,hp,one_mul]
    have hr := rank_le_of_conserved (K:=ℂ) σ.symm g hg
      (fun i => by simpa only [Equiv.apply_symm_apply] using (hi (σ.symm i)).symm)
    rw [ite_eq_left h,add_zero,basisPerm_val]
    have hl := compulsory (K:=ℂ) (r:=(basisMap ℂ σ.symm - 1).rank)
      ⟨_,hu,by rw [basisPerm_val]⟩
    omega
  · obtain ⟨σ,hs,hp,hr⟩ := exchanges (S:=S) (bridge D t) s
    refine ⟨σ.symm,supported hs,perm_clock σ hp,?_⟩
    have hl := hn.2 (show (basisMap ℂ σ.symm - 1).rank ∈ ranks ℂ (program D s t) S from
      ⟨_,supported hs,by rw [basisPerm_val]⟩)
    rw [ite_eq_right h] at hl ⊢
    rw [basisPerm_val]
    have hx : Fintype.card (Option X) = Fintype.card X+1 := Fintype.card_option
    omega
end QGCT.Return
