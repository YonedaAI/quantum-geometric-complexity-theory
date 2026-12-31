module

public import QGCT.Quantum.RoutingBudget
public import QGCT.Quantum.SwitchPin

/-!
# Routing weights for arbitrary sets of matrix coordinates

A row is charged for its own forbidden entries and those of the
distinguished tail. Every other active row accounts for at least one
entry in the total number of pins.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv Relation

namespace QGCT.Quantum.Routing

open QGCT.Quantum.Switch
open Cslib.ForMathlib.Equiv.Perm (matrixBits matrixBits_finProdFinEquiv)

variable {m : ℕ} {R S : Finset (Fin (m*m))} {a b p q : Fin m} {e : Fin (m*m)}
  {x y z : BitString (m*m)}

def heads (R : Finset (Fin (m*m))) (p : Fin m) :=
  univ.filter fun q => edge p q ∈ R

def rows (R : Finset (Fin (m*m))) (a : Fin m) :=
  (univ.erase a).filter fun p => (heads R p).Nonempty

def blocked (R : Finset (Fin (m*m))) (a p : Fin m) := heads R a ∪ heads R p

@[simp] lemma mem_heads : q ∈ heads R p ↔ edge p q ∈ R :=
  mem_filter.trans (and_iff_right (mem_univ _))

@[simp] lemma mem_rows : p ∈ rows R a ↔ p ≠ a ∧ (heads R p).Nonempty := by simp [rows]

/-- For each possible remaining set of rows, there is a row whose
forbidden positions fit into the remaining supply. -/
def Sufficient (R : Finset (Fin (m*m))) (a : Fin m) :=
  Budget (m-1) (rows R a) (blocked R a)

lemma sufficient_uniform {q : ℕ} (hc : (rows R a).card + q + 2 ≤ m)
    (hh : ∀ p ∈ rows R a, (blocked R a p).card ≤ q) : Sufficient R a :=
  uniform (by omega) hh

lemma row_sum (R : Finset (Fin (m*m))) : ∑ p, (heads R p).card = R.card := by
  let row := fun e : Fin (m*m) => (finProdFinEquiv.symm e).1
  calc
    _ = ∑ p, (R.filter fun e => row e = p).card := by
      refine sum_congr rfl fun p _ => ?_
      have he : (heads R p).image (edge p) = R.filter fun e => row e = p := by
        ext e
        obtain ⟨⟨u,v⟩,rfl⟩ := finProdFinEquiv.surjective e
        simp only [mem_filter,row,Equiv.symm_apply_apply]
        by_cases h : p = u
        · subst u; simp [edge]
        simp [edge,h,Ne.symm h]
      rw [← he,card_image_of_injective]
      exact fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)
    _ = _ := (card_eq_sum_card_fiberwise (f:=row) (t:=univ) (fun _ _ => mem_univ _)).symm

lemma row_capacity (hp : p ∈ rows R a) :
    (heads R a).card + (heads R p).card + ((rows R a).erase p).card ≤ R.card := by
  let X := (rows R a).erase p
  have h₁ : p ∉ X := notMem_erase _ _
  have h₂ : a ∉ insert p X := by
    simp [X,(mem_rows.mp hp).1.symm]
  have he : X.card ≤ ∑ v ∈ X, (heads R v).card := by
    calc
      _ = ∑ _ ∈ X, 1 := by simp
      _ ≤ _ := sum_le_sum fun _ hv => card_pos.mpr (mem_rows.mp (mem_of_mem_erase hv)).2
  have h : ∑ v ∈ insert a (insert p X), (heads R v).card ≤ R.card := by
    rw [← row_sum R]
    exact sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert h₂,sum_insert h₁] at h
  exact (Nat.add_le_add_left he _).trans (by rwa [add_assoc])

theorem sufficient_card (hc : R.card + 3 ≤ m) (a : Fin m) : Sufficient R a := by
  rintro X hs ⟨p,hp⟩
  have h := row_capacity (hs hp)
  rw [card_erase_of_mem (hs hp)] at h
  have := card_union_le (heads R a) (heads R p)
  have := card_pos.mpr (show X.Nonempty from ⟨p,hp⟩)
  have := card_pos.mpr (show (rows R a).Nonempty from ⟨p,hs hp⟩)
  exact ⟨p,hp,by unfold blocked;omega⟩

end QGCT.Quantum.Routing
