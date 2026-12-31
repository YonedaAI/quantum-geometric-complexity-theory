module

public import QGCT.Masking.QueryVectorLine

/-!
# Joint dictionaries for matching input and output restrictions
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}
open QGCT.Langlands.Arithmetic

namespace Fiber

variable {I : Type*} {N : ℕ}

local notation "R" => (I → BitString n)

theorem joint_dictionary (hw : 0<w) (F : BitString N → BitString N) (q : Mode)
    (hc : q.cost (coordinates F) ≤ k) (b : Fin N → Fin w) :
    ∃ Y : Dictionary w k,
      coordinates (fun x : BitString w => x ∘ b) ⊆ coordinates Y.val ∧
      coordinates (fun x : BitString w => F (x ∘ b)) ⊆ coordinates Y.val := by
  let P := fun x : BitString w => x ∘ b
  let G := fun x => Fin.append (P x) (F (P x))
  have hf : coordinates P ⊆ inputs w := by
    rintro _ ⟨i,rfl⟩
    exact ⟨b i,rfl⟩
  have hp : poolCost (coordinates P) = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact ((optimalPrice w).mono hf).trans (optimalPrice w).free.le
  have hg : coordinates G ⊆ inputs w ∪ coordinates (F ∘ P) := by
    rintro _ ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left i => exact Or.inl (hf ⟨i,funext fun x => (Fin.append_left (P x) (F (P x)) i).symm⟩)
    | right i => exact Or.inr ⟨i,funext fun x => (Fin.append_right (P x) (F (P x)) i).symm⟩
  have hh := maximum_substitution P (coordinates F)
  rw [coords_comp] at hh
  have he : Mode.prices.cost (coordinates G) ≤ k := by
    apply Nat.ceil_le.mpr
    exact (maximum_inputs hg).trans (hh.trans ((add_le_add_left (maximum_cost _) _).trans
      (by rw [hp,Nat.cast_zero,zero_add];exact (q.price_le _).trans (Nat.cast_le.mpr hc))))
  obtain ⟨Y,hY⟩ := dictionary hw Mode.prices G he
  refine ⟨Y,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hY ⟨Fin.castAdd N i,funext fun x => Fin.append_left (P x) (F (P x)) i⟩
  rintro _ ⟨i,rfl⟩
  exact hY ⟨Fin.natAdd N i,funext fun x => Fin.append_right (P x) (F (P x)) i⟩

def panel (Y : Dictionary w k) (a : I → Fin n → Fin (w+k)) (z : BitString w) : R :=
  fun i j => Y.val z (a i j)

def Matched (u v : BitString n → R) (Y : Dictionary w k) : Prop :=
  ∃ a b : I → Fin n → Fin (w+k),
    (∀ x, ∃ z, panel Y a z = u x) ∧
      ∀ x z, panel Y a z = u x ↔ panel Y b z = v x

theorem Matched.symm {u v : BitString n → R} {Y : Dictionary w k} (hm : Matched u v Y) :
    Matched v u Y := by
  obtain ⟨a,b,ha,hb⟩ := hm
  refine ⟨b,a,fun x => ?_,fun x z => (hb x z).symm⟩
  obtain ⟨z,hz⟩ := ha x
  exact ⟨z,(hb x z).mp hz⟩

theorem panel_repr (Y : Dictionary w k) (F : BitString w → BitString N)
    (a : I × Fin n ≃ Fin N) (h : coordinates F ⊆ coordinates Y.val) :
    ∃ b : I → Fin n → Fin (w+k), ∀ z, panel Y b z = (pack a).symm (F z) := by
  have hh (i : I) (j : Fin n) : ∃ t, ∀ z, Y.val z t = F z (a (i,j)) := by
    obtain ⟨l,hl⟩ := h (show (fun z => F z (a (i,j))) ∈ coordinates F from ⟨a (i,j),rfl⟩)
    exact ⟨l,fun z => congrFun hl z⟩
  choose b hb using hh
  exact ⟨b,fun z => funext fun i => funext fun j => hb i j z⟩

theorem matched (a b : I × Fin n ≃ Fin N) (ρ : Equiv.Perm R)
    (q : Mode) (hc : q.cost (coordinates (packedPermutation a b ρ)) ≤ k)
    (u v : BitString n → R) (hu : ∀ x, ρ (u x) = v x)
    (hd : #(vary (pack a ∘ u)) ≤ d) :
    ∃ Y : Dictionary (d+2) k, Matched u v Y := by
  obtain ⟨l,hl⟩ := vary_project _ hd
  obtain ⟨Y,h₁,h₂⟩ := joint_dictionary (by omega : 0<d+2) _ q hc l
  obtain ⟨A,hA⟩ := panel_repr Y _ a h₁
  obtain ⟨B,hB⟩ := panel_repr Y _ b h₂
  refine ⟨Y,A,B,fun x => ?_,fun x z => ?_⟩
  · obtain ⟨z,hz⟩ := hl x
    refine ⟨z,?_⟩
    rw [hA,hz]
    simp
  rw [hA,hB,← hu,perm_packed]
  simp

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
