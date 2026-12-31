module

public import QGCT.Catalog.SATScreen

/-!
# Splice both copies of an address at the same offset

The SAT panel contains every name formed by exchanging a suffix
between two other names. This describes what the mixed word means
even when its address lies outside the chosen rejecting subset.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Paired

theorem digits_inj : Function.Injective (@digits d) := by
  intro i j h
  apply number_inj
  apply encNat.injective
  rw [encoded,encoded,h]

theorem realizes (w : List Bool) (hw : w.length = d) :
    ∃ i : Name d, digits i = w := by
  choose f hf using fun i : Name d => words (digits_length i)
  have hi : Function.Injective f := by
    intro i j h
    exact digits_inj ((hf i).symm.trans ((congrArg List.ofFn h).trans (hf j)))
  have hs := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,by simp [Name,BitString]⟩).2
  obtain ⟨v,hv⟩ := words hw
  obtain ⟨i,rfl⟩ := hs v
  exact ⟨i,(hf i).symm.trans hv⟩

theorem join (i j : Name d) {t : ℕ} (ht : t ≤ d) :
    ∃ u : Name d, (digits u).take t = (digits i).take t ∧
      (digits u).drop t = (digits j).drop t := by
  have hl : ((digits i).take t).length = t := by simp [min_eq_left ht]
  obtain ⟨u,hu⟩ := realizes ((digits i).take t ++ (digits j).drop t)
    (show _ = d by rw [List.length_append,hl,List.length_drop,digits_length]; omega)
  exact ⟨u,by simp [hu,hl],by simp [hu,hl]⟩

def seven : List Bool := [true,true,true,true,true,true,true]

theorem seven_head (a : List Bool) (v : Bool) : ∃ w, cells a ++ ending v = seven ++ w := by
  cases a with
  | nil =>
    cases v
    · exact ⟨(ending false).drop 7,rfl⟩
    exact ⟨(ending true).drop 7,rfl⟩
  | cons b a => exact ⟨b :: (cells a ++ ending v),rfl⟩

theorem take_cells {i j : Name d} {t r : ℕ} (ht : t ≤ d)
    (hr : r ≤ 8*t+7) (he : (digits i).take t = (digits j).take t) (v : Bool) :
    (cells (digits i) ++ ending v).take r = (cells (digits j) ++ ending v).take r := by
  rw [← List.take_append_drop t (digits i),← List.take_append_drop t (digits j)]
  obtain ⟨a,ha⟩ := seven_head ((digits i).drop t) v
  obtain ⟨b,hb⟩ := seven_head ((digits j).drop t) v
  simp only [cells_append,List.append_assoc,ha,hb,he]
  rw [← List.append_assoc,← List.append_assoc]
  have hr' : r ≤ (cells ((digits j).take t) ++ seven).length := by
    simpa [min_eq_left ht,seven] using hr
  rw [List.take_append_of_le_length hr',List.take_append_of_le_length hr']

theorem drop_cells {i j : Name d} {t r : ℕ} (hr : 8*t ≤ r)
    (he : (digits i).drop t = (digits j).drop t) (v : Bool) :
    (cells (digits i) ++ ending v).drop r = (cells (digits j) ++ ending v).drop r := by
  rw [← List.take_append_drop t (digits i),← List.take_append_drop t (digits j)]
  have hd (z : Name d) : (cells ((digits z).take t)).drop r = [] :=
    List.drop_eq_nil_of_le (by simp; omega)
  simp only [cells_append,List.append_assoc,List.drop_append,hd,he,cells_length,List.length_take,digits_length]

variable {i j u : Name d} {t r : ℕ}

theorem splice_left (ht : t ≤ d) (h₁ : 8*t ≤ r) (h₂ : r ≤ 8*t+7)
    (hi : (digits u).take t = (digits i).take t)
    (hj : (digits u).drop t = (digits j).drop t) :
    (sample p i i).take r ++ (sample p j j).drop r = sample p u j := by
  have h (z : Name d) : r ≤ (cells (digits z) ++ ending true).length := by simp; omega
  rw [pieces,pieces,pieces]
  simp only [List.append_assoc (cells _ ++ ending true),List.take_append_of_le_length (h _),
    List.drop_append_of_le_length (h _)]
  rw [← take_cells ht h₂ hi,← drop_cells h₁ hj,← List.append_assoc,List.take_append_drop]

theorem splice_right (ht : t ≤ d) (h₁ : 8*t ≤ r) (h₂ : r ≤ 8*t+7)
    (hi : (digits u).take t = (digits i).take t)
    (hj : (digits u).drop t = (digits j).drop t) :
    (sample p i i).take (8*d+19+11*p+r) ++ (sample p j j).drop (8*d+19+11*p+r) =
    sample p i u := by
  have h (z : Name d) : (cells (digits z) ++ ending true ++ middle p).length =
      8*d+19+11*p := by simp [Nat.add_assoc]
  have ht' (z : Name d) : (cells (digits z) ++ ending true ++ middle p).length ≤
      8*d+19+11*p+r := (h z).le.trans (Nat.le_add_right _ _)
  rw [pieces,pieces,pieces,List.take_append,List.drop_append,List.take_of_length_le (ht' _),
    List.drop_eq_nil_of_le (ht' _),List.nil_append,h,h,Nat.add_sub_cancel_left,
    ← take_cells ht h₂ hi,← drop_cells h₁ hj,List.append_assoc,List.take_append_drop]

end Paired

end QGCT.Catalog.Split
