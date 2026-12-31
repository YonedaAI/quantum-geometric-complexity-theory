module

public import QGCT.Gap.TourAtom

/-!
# Orienting matched NAND and NOR outputs together

NAND demands the other argument be true. NOR demands it be
false. Two obligations on a pair are compatible since they
cannot refer to the same matched output.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Tournament.Decreasing

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {g : BooleanFunction n} {i j : Fin n}

open Slices.Support
variable {a : Bool} {I : Finset (Fin n)}

theorem atom_ne (h : i ≠ j) : atom true i j ≠ atom false i j := by
  intro he
  have hu := congrFun he (fun k => decide (k = i))
  simp [atom,h.symm] at hu

theorem visible (T : Tests n) (h : i ≠ j → T.row i j = a) :
    T.Change i (atom a i j) := by
  by_cases he : i = j
  · subst j; simp [Tests.Change,atom_self,negwire,Tests.low,Tests.high]
  specialize h he
  cases a <;> simp [Tests.Change,atom,Tests.low,Tests.high,Ne.symm he,h]

theorem Form.noninput (hf : Form f) : f ∉ inputs n := by
  rintro ⟨i,rfl⟩
  rcases hf with ⟨a,he⟩ | ⟨a,j,k,he⟩
  · have h₀ : false = a := congrFun he (fun _ => false)
    have h₁ : true = a := congrFun he (fun _ => true)
    exact Bool.false_ne_true (h₀.trans h₁.symm)
  have hu := congrFun he (fun _ => false)
  cases a <;> simp [atom] at hu

def extra (S : Pool n) : Pool n := {f | f ∈ S ∧ (support f).card ≠ 1}

def count (S : Pool n) := Nat.card (extra S) + Slots.minimum support S.toFinset

def Family (S : Pool n) := ∀ f ∈ S, Form f

namespace Family

variable (h : Family S)
include h

theorem guard : Guarded (extra S) := by
  refine ⟨fun f hf => (h f hf.1).noninput,?_⟩
  intro o v hf hu
  let f := applyGate o v
  have ha : Form f := h _ hf.1
  rcases ha with ⟨a,he⟩|⟨a,i,j,he⟩
  · obtain ⟨x,y,hxy⟩ := hu
    change f x ≠ f y at hxy
    rw [he] at hxy
    exact (hxy rfl).elim
  have hg : Guarded ({f} : Pool n) := by
    apply guarded
    · rintro g rfl
      rw [he]
      cases a <;> simp [atom]
    · rintro g rfl
      rw [he]
      cases a <;> simp [atom]
    rintro g rfl k hk
    exact hf.2 (by change (support f).card = 1; rw [show f = negwire k from hk,support_neg,
      card_singleton])
  exact hg.parents o v (Set.mem_singleton _) hu

end Family

abbrev Assignment (S : Pool n) := Slots.Matching support S.toFinset

namespace Assignment

variable (M : Assignment S)

def asks (i j : Fin n) :=
  (i ∈ M.chosen ∧ M.edge i = atom true i j) ∨ (j ∈ M.chosen ∧ M.edge j = atom false j i)

theorem skew (i j : Fin n) (he : i ≠ j) (hu : asks M i j) (hv : asks M j i) : False := by
  rcases hu with ⟨hi,hi'⟩|⟨hj,hj'⟩ <;> rcases hv with ⟨hk,hk'⟩|⟨hl,hl'⟩
  · exact he (M.distinct i hi j hk (by rw [hi',hk',atom_swap]))
  · exact atom_ne he (hi'.symm.trans hl')
  · exact atom_ne he.symm (hk'.symm.trans hj')
  exact he (M.distinct i hl j hj (by rw [hl',hj',atom_swap]))

def tests := extend (asks M) (skew M)

theorem row (hi : i ∈ M.chosen) (he : M.edge i = atom a i j) (hn : i ≠ j) :
    (tests M).row i j = a := by
  cases a with
  | true => exact decide_eq_true (.inl (.inl ⟨hi,he⟩) : orient (asks M) i j)
  | false =>
    have hr : asks M j i := .inr ⟨hi,he⟩
    have hs : ¬ asks M i j := skew M j i hn.symm hr
    simp [tests,extend,orient,hr,hs]

theorem coverage (h : Family S) : M.chosen ⊆ tags (tests M).Read S := by
  intro i hi
  have hf : M.edge i ∈ S := Set.mem_toFinset.mp (M.valid i hi)
  have hp := h _ hf
  obtain ⟨a,j,he⟩ := hp.input (M.inside i hi)
  apply mem_tags.mpr
  refine ⟨_,hf,hp.noninput,?_⟩
  rw [he]
  exact visible _ (row M hi he)

end Assignment

theorem Family.lower (h : Family S) : ∃ p : SubmodPrice n 1, count S ≤ p.value S := by
  obtain ⟨M,hM⟩ := Slots.matching support S.toFinset
  let T := Assignment.tests M
  refine ⟨T.price h.guard,?_⟩
  change _ ≤ (tags T.Read S).card + (tags (target (extra S)) S).card
  have he := card_le_card (tags_mono (target (extra S))
    (show extra S ⊆ S from fun _ hf => hf.1))
  rw [target_full] at he
  rw [count,← hM,Nat.add_comm]
  exact Nat.add_le_add (card_le_card (Assignment.coverage M h)) he

end QGCT.Gap.Library.Tournament.Decreasing
