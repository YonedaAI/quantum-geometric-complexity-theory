module

public import QGCT.Quantum.SatTraceBounds

/-!
# Syntactic supports on the actual SAT input positions
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

variable {S T U : Block n k} {s t : Signs n k} {x y : BitString n}
    {X : Finset (BitString n)} {I : Type}

lemma exists_position (p : Program signature n k) (w : Wire n k) :
    ∃ i : Fin (width p), (layout p).get i = .inr w := by
  have h : w ∈ visible (layout p) := by rw [visible_layout];simp
  obtain ⟨c,hc,e⟩ := List.mem_filterMap.mp h
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hc
  refine ⟨i,hi.trans ?_⟩
  cases c with
  | inl b => exact False.elim ((show (none : Option (Wire n k)) ≠ some w from by simp) e)
  | inr u => exact congrArg Sum.inr (Option.some.inj e)

/-- The concrete position of this literal sign in the SAT input. -/
def pos (p : Program signature n k) (w : Wire n k) : Fin (width p) :=
  (exists_position p w).choose

lemma get_pos (p : Program signature n k) (w : Wire n k) :
    (layout p).get (pos p w) = .inr w := (exists_position p w).choose_spec

lemma pos_injective (p : Program signature n k) : Function.Injective (pos p) := by
  intro u v e
  exact Sum.inr.inj ((get_pos p _).symm.trans ((congrArg _ e).trans (get_pos p _)))

lemma pos_unique {i : Fin (width p)} {w : Wire n k}
    (h : (layout p).get i = .inr w) : pos p w = i := by
  have hd : (visible (layout p)).Nodup := by rw [visible_layout];exact nodup_toList _
  change List.Pairwise (· ≠ ·) ((layout p).filterMap variableAt) at hd
  rw [List.pairwise_filterMap,List.pairwise_iff_getElem] at hd
  have he : variableAt ((layout p).get i) = some w := by rw [h];rfl
  have hp : variableAt ((layout p).get (pos p w)) = some w := by rw [get_pos];rfl
  apply Fin.ext
  rcases lt_trichotomy (pos p w).val i.val with hl|e|hr
  · exact (hd _ _ (pos p w).isLt i.isLt hl _ hp _ he rfl).elim
  · exact e
  exact (hd _ _ i.isLt (pos p w).isLt hr _ he _ hp rfl).elim

@[simp] lemma word_pos (p : Program signature n k) (s : Signs n k) (w : Wire n k) :
    word p s (pos p w) = s w := by rw [word,get_pos];rfl

def pull (p : Program signature n k) (D : Finset (Fin (width p))) : Block n k :=
  univ.filter fun w => pos p w ∈ D

variable {D E : Finset (Fin (width p))}

@[simp] lemma mem_pull {w : Wire n k} : w ∈ pull p D ↔ pos p w ∈ D := by
  simp [pull]

@[simp] lemma pull_union (p : Program signature n k) (D E : Finset (Fin (width p))) :
    pull p (D ∪ E) = pull p D ∪ pull p E := by ext;simp

@[simp] lemma pull_inter (p : Program signature n k) (D E : Finset (Fin (width p))) :
    pull p (D ∩ E) = pull p D ∩ pull p E := by ext;simp

lemma pull_card (p : Program signature n k) (D : Finset (Fin (width p))) :
    (pull p D).card ≤ D.card := by
  rw [← card_image_of_injective _ (pos_injective p)]
  apply card_le_card
  exact image_subset_iff.mpr fun _ hw => mem_pull.mp hw

lemma word_agree (h : agree (pull p D) s t) : ∀ i ∈ D, word p s i = word p t i := by
  intro i hi
  cases he : (layout p).get i with
  | inl b => rw [word,word,he];rfl
  | inr w =>
    rw [← pos_unique he] at hi ⊢
    rw [word_pos,word_pos]
    exact h _ (mem_pull.mpr hi)

end QGCT.Quantum.SatTrace
