module

public import QGCT.Catalog.PivotCover

/-!
# The nonconstant first gate of a full available pool

Ignore both constants in addition to the inputs. The first wire
outside this base must still be an ordinary first gate from the
inputs. There are only m² possibilities.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Pivot

variable {n : ℕ}

variable {f g : BooleanFunction m}

def base (m : ℕ) : Pool m := inputs m ∪ {f | Unary.Constant f}

theorem base_const (b : Bool) : (fun _ => b) ∈ base m := Or.inr ⟨b,rfl⟩

theorem base_input (i : Fin m) : (fun x => x i) ∈ base m := Or.inl ⟨i,rfl⟩

theorem and_raw (i j : Fin m) :
    (fun x : BitString m => x i && x j) ∈ base m ∪ Set.range raw := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact Or.inr ⟨(i,j), by simp [raw,Single.pair,h.ne,h]⟩
  · left; simpa using base_input i
  exact Or.inr ⟨(j,i), by simp [raw,Single.pair,h.ne,h,Bool.and_comm]⟩

theorem base_and (hf : f ∈ base m) (hg : g ∈ base m) :
    (fun x => f x && g x) ∈ base m ∪ Set.range raw := by
  rcases hf with ⟨i,rfl⟩|⟨b,rfl⟩
  · rcases hg with ⟨j,rfl⟩|⟨b,rfl⟩
    · exact and_raw i j
    left
    cases b
    · simpa using base_const (m := m) false
    simpa using base_input i
  left
  cases b
  · simpa using base_const (m := m) false
  simpa using hg

theorem or_raw (i j : Fin m) :
    (fun x : BitString m => x i || x j) ∈ base m ∪ Set.range raw := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact Or.inr ⟨(j,i), by simp [raw,Single.pair,h.ne',h.not_gt,Bool.or_comm]⟩
  · left; simpa using base_input i
  exact Or.inr ⟨(i,j), by simp [raw,Single.pair,h.ne',h.not_gt]⟩

theorem base_or (hf : f ∈ base m) (hg : g ∈ base m) :
    (fun x => f x || g x) ∈ base m ∪ Set.range raw := by
  rcases hf with ⟨i,rfl⟩|⟨b,rfl⟩
  · rcases hg with ⟨j,rfl⟩|⟨b,rfl⟩
    · exact or_raw i j
    left
    cases b
    · simpa using base_input i
    simpa using base_const (m := m) true
  left
  cases b
  · simpa using hg
  simpa using base_const (m := m) true

theorem base_next (h : Next (base m) f) :
    f ∈ base m ∪ Set.range raw := by
  obtain ⟨o,v,hv,rfl⟩ := h
  cases o with
  | const b => exact Or.inl (base_const b)
  | and => exact base_and (hv 0) (hv 1)
  | or => exact base_or (hv 0) (hv 1)
  | not =>
    change (fun x => !v 0 x) ∈ base m ∪ Set.range raw
    rcases hv 0 with ⟨i,hi⟩|⟨b,hb⟩
    · rw [← hi]
      exact Or.inr ⟨(i,i),by simp [raw,Single.pair]⟩
    rw [hb]
    exact Or.inl (base_const (!b))

theorem first {A : Pool m} (ha : Internal A) (hn : ¬ A ⊆ base m) :
    ∃ i : Index m, raw i ∈ A := by
  by_contra h
  apply hn
  apply ha.2
  refine ⟨Set.subset_union_left,fun {f} hf hn => ?_⟩
  rcases base_next hn with ht|⟨i,rfl⟩
  · exact ht
  exact (h ⟨i,hf⟩).elim

end Pivot

end QGCT.Catalog
