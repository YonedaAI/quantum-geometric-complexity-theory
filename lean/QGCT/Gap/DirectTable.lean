module

public import QGCT.Gap.DirectProject

/-!
# Selector obstructions on a partial truth table

The mask contradiction still holds when every negative
row with two or three selectors is omitted. In particular
it holds for each of the three favored promises.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {f : Wire 7} {l : Vertex} {p : Row}

def thin (p : Row) := (p 3 = false ∧ p 4 = false) ∨
  (p 3 = false ∧ p 5 = false) ∨ (p 4 = false ∧ p 5 = false)

def required (p : Row) := seven p = true ∨ thin p

instance (p : Row) : Decidable (required p) := by
  unfold required thin
  infer_instance

theorem thin_favored (h : thin p) (hp : seven p = false) (l : Vertex) : Favored l p := by
  have hh (a b : Vertex) (ha : a ∈ selectors) (hb : b ∈ selectors) (hne : a ≠ b)
      (h : p a = false ∧ p b = false) : Favored l p := by
    by_cases he : a = l
    · exact ⟨hp,b,hb,by exact he ▸ hne.symm,h.2⟩
    exact ⟨hp,a,ha,he,h.1⟩
  rcases h with h|h|h
  · exact hh 3 4 (by decide) (by decide) (by decide) h
  · exact hh 3 5 (by decide) (by decide) (by decide) h
  exact hh 4 5 (by decide) (by decide) (by decide) h

theorem Fits.on_required (hf : Fits seven (Favored l) f) (h : required p) : f p = seven p := by
  cases he : seven p with
  | false => exact hf.reject _ (thin_favored (h.resolve_left (Bool.eq_false_iff.mp he)) he l)
  | true => exact hf.accept _ he

def silent (i a : Slot) (α : Bool) (b : Slot) (β : Bool) :=
  (a = b ∧ α ≠ β) ∨ ∀ k,
    required (fixedRow i a b α β k true) → required (fixedRow i a b α β k false) →
    seven (fixedRow i a b α β k true) = seven (fixedRow i a b α β k false)

instance (i a b : Slot) (α β : Bool) : Decidable (silent i a α b β) := by
  unfold silent
  infer_instance

variable {i a b u v : Slot} {α β γ δ : Bool}

theorem silent_of (hf : Fits seven (Favored l) f) (hia : i ≠ a) (hib : i ≠ b)
    (h : Mute f i.castSucc a.castSucc α b.castSucc β) :
    silent i a α b β := by
  by_cases he : a = b ∧ α ≠ β
  · exact Or.inl he
  right
  intro k ht hf'
  rw [← hf.on_required ht,← hf.on_required hf']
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
set_option maxHeartbeats 3500000 in
theorem thin_table : ∀ i : Slot, 3 ≤ i.val →
    ∀ a u : Slot, i ≠ a → i ≠ u → a ≠ u →
    ∀ α, (∃ η, silent u i η a (!α)) →
    ∀ b v : Slot, i ≠ b → i ≠ v → a ≠ v → b ≠ u → b ≠ v → u ≠ v →
    ∀ γ, (∃ η, silent v i η b (!γ)) → silent i a α b γ →
    ∀ β, silent i u β b γ →
    ∀ δ, silent i a α v δ → ¬ silent i u β v δ := by decide

theorem promise_no_selector (hi : 3 ≤ i.val)
    (hf : Fits seven (Favored l) f) (h : Masks f i.castSucc a.castSucc u.castSucc b.castSucc v.castSucc α β γ δ) :
    False := by
  have ia := mt (congrArg Fin.castSucc) h.ia
  have ib := mt (congrArg Fin.castSucc) h.ib
  have iu := mt (congrArg Fin.castSucc) h.iu
  have iv := mt (congrArg Fin.castSucc) h.iv
  have au := mt (congrArg Fin.castSucc) h.au
  have bv := mt (congrArg Fin.castSucc) h.bv
  obtain ⟨η,hη⟩ := h.left
  obtain ⟨ξ,hξ⟩ := h.right
  exact thin_table i hi a u ia iu au α ⟨η,silent_of hf (Ne.symm iu) (Ne.symm au) hη⟩
    b v ib iv (mt (congrArg Fin.castSucc) h.av) (mt (congrArg Fin.castSucc) h.bu) bv
    (mt (congrArg Fin.castSucc) h.uv) γ ⟨ξ,silent_of hf (Ne.symm iv) (Ne.symm bv) hξ⟩
    (silent_of hf ia ib h.ab_mask) β (silent_of hf iu ib h.ub_mask)
    δ (silent_of hf ia iv h.av_mask) (silent_of hf iu iv h.uv_mask)

end QGCT.Gap.PairTests
