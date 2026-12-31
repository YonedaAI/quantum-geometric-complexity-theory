module

public import QGCT.Gap.TupleBundleSingle

/-!
# Preparing all enabled labels without mixed gates

Old signals are independent of the address. A single label
term is isolated. Every live section of the OR of label
terms has already been supplied by its own term.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Bundle

open PairTests.Isolation (Static nonstatic_values)
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin d → BooleanFunction n} {π : Fin k → Fin d}
  {i j : Fin k} {l : Fin d}


namespace Single

open Probe

variable {f : BooleanFunction n}
  {U : Pool (n+k+(k+1))} {I : Finset (Fin k)} {g : ℕ}


theorem inherited {z : BooleanFunction (n+k+(k+1))}
    (h : ∀ i, Cut.Live (pin (n+k) (mark i)) z →
      ∃ x ∈ U, x ∘ pin (n+k) (mark i) = z ∘ pin (n+k) (mark i) ∧ sees x i) :
    ¬ Probe.Mixed U z := by
  rintro ⟨_,i,⟨hl,h'⟩,_⟩
  obtain ⟨x,hx,he,hs⟩ := h i hl
  rcases h' with h'|⟨_,h'⟩
  · exact h' _ hx _ he
  exact h' _ hx hs (fun ⟨b,hb⟩ => hl ⟨b,he.symm.trans hb⟩)

theorem bucket_zero (n : ℕ) (I : Finset (Fin k)) :
    bucket n I ∘ pin (n+k) (mark 0) = fun _ => false := by
  funext x
  simp [bucket,tag,label,meetBit,pin,mark]

theorem bucket_mark (n : ℕ) (I : Finset (Fin k)) (i : Fin k) :
    bucket n I ∘ pin (n+k) (mark i.succ) = if i ∈ I then key n i else fun _ => false := by
  funext x
  by_cases h : i ∈ I <;> simp [bucket,tag,label,key,enable,meetBit,pin,mark,h]

theorem key_nonconstant (n : ℕ) (i : Fin k) : ¬ Static (key n i) := by
  rintro ⟨b,hb⟩
  have h := congrFun hb (fun _ => !b)
  change (!b) = b at h
  simp at h

theorem bucket_unmixed (h : ∀ i ∈ I, tag n i ∈ U) :
    ¬ Probe.Mixed U (bucket n I) := by
  apply inherited
  intro i hl
  cases i using Fin.cases with
  | zero => exact (hl ⟨false,bucket_zero _ _⟩).elim
  | succ i =>
    have hi : i ∈ I := by
      by_contra hn
      exact hl ⟨false,(bucket_mark _ _ _).trans (ite_eq_right hn)⟩
    refine ⟨_,h i hi,?_,(leaf_event (key_nonconstant n) i).1⟩
    change leaf (key n) i ∘ _ = _
    rw [leaf_mark,bucket_mark,ite_eq_left rfl,ite_eq_left hi]

def source (f : BooleanFunction n) (k : ℕ) := up k {f ∘ trim n k}

def stocked (f : BooleanFunction n) (I : Finset (Fin k)) :=
  tag n '' (I : Set (Fin k)) ∪ source f k

theorem stock (f : BooleanFunction n) (I : Finset (Fin k)) :
    Clean (stocked f I) (poolCost {f ∘ trim n k} + I.card) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [stocked,coe_empty,Set.image_empty,Set.empty_union,card_empty,Nat.add_zero]
    exact clean_old _ _
  | @insert i I hi ih =>
    rw [stocked,coe_insert,Set.image_insert_eq,Set.insert_union,card_insert_of_notMem hi,← Nat.add_assoc _ I.card 1]
    let w := fun j : Fin 2 => if j.val = 0 then label n i else enable n i
    have hw (j) : w j ∈ stocked f I := by
      right
      left
      unfold w
      split <;> exact ⟨_,rfl⟩
    exact ih.extend (o:=.and) (w:=w) hw rfl (leaf_unmixed (v:=key n) i _)

def base (f : BooleanFunction n) (k : ℕ) := stocked f (univ : Finset (Fin k))

theorem prepare (f : BooleanFunction n) (I : Finset (Fin k)) (hI : I.Nonempty) :
    Clean (insert (bucket n I) (base f k)) (poolCost {f ∘ trim n k}+k+(I.card-1)) := by
  induction I using Finset.induction_on with
  | empty => exact (not_nonempty_empty hI).elim
  | @insert i I hi ih =>
    have ht (j : Fin k) : tag n j ∈ base f k :=
      Or.inl ⟨j,mem_univ j,rfl⟩
    rcases eq_empty_or_nonempty I with rfl|h
    · have he : bucket n (insert i ∅) = tag n i := by funext x; simp [bucket]
      rw [he,Set.insert_eq_of_mem (ht i)]
      simpa [base] using stock f (univ : Finset (Fin k))
    let U := insert (bucket n I) (base f k)
    let w := fun j : Fin 2 => if j.val = 0 then tag n i else bucket n I
    have hw (j) : w j ∈ U := by
      unfold w
      split
      · exact Set.mem_insert_of_mem _ (ht i)
      exact Set.mem_insert _ _
    have he : applyGate .or w = bucket n (insert i I) := by
      funext x
      change (tag n i x || bucket n I x) = _
      apply Bool.eq_iff_iff.mpr
      simp [bucket]
    have ht' := (ih h).extend (o:=.or) (w:=w) hw he
      (bucket_unmixed (fun j _ => Set.mem_insert_of_mem _ (ht j)))
    have hh := card_pos.mpr h
    rw [card_insert_of_notMem hi,show I.card+1-1 = I.card-1+1 by omega,← Nat.add_assoc _ (I.card-1) 1]
    exact ht'.weaken (Set.insert_subset_insert (Set.subset_insert _ _))

end Single

end Bundle

end QGCT.Gap.Tuple