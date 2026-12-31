module

public import QGCT.Gap.PairRigidShape

/-!
# Small control table inside one component

Use rows with two prescribed controls, a toggled variable,
and at most one additional true variable. No selector
admits the resulting six necessary mask conditions.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

abbrev Slot := Fin 6

def fixedRow (i a b : Slot) (α β : Bool) (k : Vertex) (t : Bool) : Row :=
  fun w => if w = i.castSucc then t else if w = a.castSucc then α
    else if w = b.castSucc then β else decide (w = k)

def blank (i a : Slot) (α : Bool) (b : Slot) (β : Bool) :=
  (a = b ∧ α ≠ β) ∨ ∀ k, seven (fixedRow i a b α β k true) = seven (fixedRow i a b α β k false)

instance (i a b : Slot) (α β : Bool) : Decidable (blank i a α b β) := by
  unfold blank
  infer_instance

variable {i a b u v : Slot} {α β γ δ : Bool}

theorem blank_of (hia : i ≠ a) (hib : i ≠ b)
    (h : Mute seven i.castSucc a.castSucc α b.castSucc β) :
    blank i a α b β := by
  by_cases he : a = b ∧ α ≠ β
  · exact Or.inl he
  right
  intro k
  have hh (t : Bool) : fixedRow i a b α β k t a.castSucc = α := by
    simp [fixedRow,hia.symm]
  have hv (t : Bool) : fixedRow i a b α β k t b.castSucc = β := by
    by_cases hn : a = b
    · subst b
      rw [hh]
      exact by_contra fun h => he ⟨rfl,h⟩
    simp [fixedRow,hib.symm,Ne.symm hn]
  apply h _ _ _ (hh _) (hh _) (hv _) (hv _)
  intro j hj
  by_contra hn
  exact hj (by simp [fixedRow,hn])

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem selector_table : ∀ i : Slot, 3 ≤ i.val →
    ∀ a u : Slot, i ≠ a → i ≠ u → a ≠ u →
    ∀ α, (∃ η, blank u i η a (!α)) →
    ∀ b v : Slot, i ≠ b → i ≠ v → a ≠ v → b ≠ u → b ≠ v → u ≠ v →
    ∀ γ, (∃ η, blank v i η b (!γ)) → blank i a α b γ →
    ∀ β, blank i u β b γ →
    ∀ δ, blank i a α v δ → ¬ blank i u β v δ := by decide

theorem no_selector (hi : 3 ≤ i.val)
    (h : Masks seven i.castSucc a.castSucc u.castSucc b.castSucc v.castSucc α β γ δ) :
    False := by
  have ia := mt (congrArg Fin.castSucc) h.ia
  have ib := mt (congrArg Fin.castSucc) h.ib
  have iu := mt (congrArg Fin.castSucc) h.iu
  have iv := mt (congrArg Fin.castSucc) h.iv
  have au := mt (congrArg Fin.castSucc) h.au
  have bv := mt (congrArg Fin.castSucc) h.bv
  obtain ⟨η,hη⟩ := h.left
  obtain ⟨ξ,hξ⟩ := h.right
  exact selector_table i hi a u ia iu au α ⟨η,blank_of (Ne.symm iu) (Ne.symm au) hη⟩
    b v ib iv (mt (congrArg Fin.castSucc) h.av) (mt (congrArg Fin.castSucc) h.bu) bv
    (mt (congrArg Fin.castSucc) h.uv) γ ⟨ξ,blank_of (Ne.symm iv) (Ne.symm bv) hξ⟩
    (blank_of ia ib h.ab_mask) β (blank_of iu ib h.ub_mask)
    δ (blank_of ia iv h.av_mask) (blank_of iu iv h.uv_mask)

end QGCT.Gap.PairTests
