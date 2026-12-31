module

public import QGCT.Quantum.TowerReady

/-!
# One activation budget per revision
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Tower

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon Equiv Equiv.Perm

variable {m k l : ℕ} {J : Type} {D E X F : Finset (Fin m)}
    {p a b v : Fin m} {S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool} {i : Fin (m*m)}
    {U : Fin (m*m) → Finset (Fin m)}
    {π : BitString (m*m) → Prop}

open scoped Classical

def stock (m l : ℕ) := m/l+1

theorem Marks.choose (hl : 1 ≤ l) (h : (k+1)*stock m l ≤ F.card) :
    ∃ R : Marks F l, k*stock m l ≤ (F \ R.pool).card := by
  rw [Nat.succ_mul] at h
  obtain ⟨U,_,hs,hu⟩ := exists_subsuperset_card_eq (empty_subset F) (by simp) (show stock m l ≤ F.card by omega)
  have he : m ≤ U.card*l := by
    rw [hu,stock,Nat.succ_mul,Nat.mul_comm (m/l)]
    have := Nat.div_add_mod m l
    have := Nat.mod_lt m hl
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (U × Fin l) by
      simpa using he)
  let g (v : Fin m) := ((f v).1.val,(f v).2)
  have hi : Function.Injective g := by
    intro a b hab
    apply f.injective
    exact Prod.ext (Subtype.ext (congrArg (Prod.fst (α:=Fin m) (β:=Fin l)) hab)) (congrArg (Prod.snd (α:=Fin m) (β:=Fin l)) hab)
  refine ⟨⟨U,hs,fun v => (f v).1.val,fun v => (f v).1.property,?_⟩,?_⟩
  · intro V
    let A := univ.filter fun v => (f v).1.val ∈ V
    have hsub : A.image g ⊆ V ×ˢ univ :=
      image_subset_iff.mpr fun i h =>
        mem_product.mpr ⟨(mem_filter.mp h).2,mem_univ _⟩
    have hv := card_le_card hsub
    rwa [card_image_of_injective _ hi,card_product,card_univ,Fintype.card_fin] at hv
  change k*stock m l ≤ (F \ U).card
  rw [card_sdiff_of_subset hs,hu]
  omega

theorem stock_start (_hk : 1 ≤ k) (hm : 2*k ≤ m) : k*stock m (2*k) ≤ m := by
  unfold stock
  have := Nat.mul_div_le m (2*k)
  rw [Nat.mul_assoc] at this
  rw [Nat.mul_add,Nat.mul_one]
  omega

end QGCT.Quantum.Residual.Tower
