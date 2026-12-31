module

public import QGCT.Transport.Profile
public import QGCT.Masking.QueryVectorLabelSupport

/-!
# Recognizing a seed isomorphism by one-site multiplicities
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Transport

open Matrix
variable {I J K Ω : Type*} [Fintype I] [DecidableEq I] [Field K]

open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber

/-- This test involves only the original row set, even for a large
tensor-induction index. -/
def Counts {L : Type*} [Fintype L] [DecidableEq J] (F G : L → J) :=
  ∀ b, Fintype.card {x // F x = b} = Fintype.card {x // G x = b}

section
variable {L : Type*} [Fintype L] [DecidableEq J] {F G : L → J}

theorem counts_iff :
    Counts F G ↔ ∃ e : Equiv.Perm L, ∀ x, F x = G (e x) := by
  constructor
  · intro h
    let e (b : J) := Fintype.equivOfCardEq (h b)
    refine ⟨(Equiv.sigmaFiberEquiv F).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv G)), ?_⟩
    intro x
    exact (e (F x) ⟨x,rfl⟩).property.symm
  · rintro ⟨e,he⟩ b
    exact Fintype.card_congr (Equiv.subtypeEquiv e (fun x => by rw [he x]))

def constantFiber (T : Type*) (F : L → J) (b : J) :
    {x : T → L // F ∘ x = fun _ => b} ≃ (T → {x // F x = b}) where
  toFun x i := ⟨x.val i, congrFun x.property i⟩
  invFun x := ⟨fun i => (x i).val, funext fun i => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem descend {T : Type*} [Fintype T] [Nonempty T]
    (e : Equiv.Perm (T → L)) (he : ∀ x, F ∘ x = G ∘ (e x)) : Counts F G := by
  intro b
  let p : {x : T → L // F ∘ x = fun _ => b} ≃ {x : T → L // G ∘ x = fun _ => b} :=
    Equiv.subtypeEquiv e (fun x => by rw [he x])
  have hs := Fintype.card_congr
    ((constantFiber T F b).symm.trans (p.trans (constantFiber T G b)))
  rw [Fintype.card_fun,Fintype.card_fun] at hs
  exact (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _)
    (Fintype.card_pos (α:=T)).ne').mp hs
end

/-- The determinant expansion produces a permutation on the same support.
No compatibility of this permutation with the group action is assumed. -/
theorem perm_of_support {F G : I → J} {U : GL I K} (h : LabelSupport F G U.val) :
    ∃ e : Equiv.Perm I, ∀ x, F x = G (e x) := by
  have hd : U.val.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det U.val).mp U.isUnit).ne_zero
  rw [Matrix.det_apply] at hd
  obtain ⟨e,_,he⟩ := exists_ne_zero_of_sum_ne_zero hd
  have hp : ∏ i, U.val (e i) i ≠ 0 := fun hz => he (by rw [hz,smul_zero])
  exact ⟨e,fun x => h _ _ (prod_ne_zero_iff.mp hp x (mem_univ x))⟩
end QGCT.Transport
