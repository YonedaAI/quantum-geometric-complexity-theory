module

public import QGCT.Gap.ArcForest
public import QGCT.Gap.ArcSum

/-!
# Pure products and their first failure

Allow every nonempty positive conjunction and every negative
conjunction supported on a superset of a target. Any first
departure from this class has its test changes covered by a
single prior wire, or has no changes at all.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Arc.Products

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {F : Finset (Finset (Fin n))} {A B : Finset (Fin n)} {i j : Fin n}
  {G : SimpleGraph (Fin n)}

open SimpleGraph

variable {g : BooleanFunction n}

def Clean (F : Finset (Finset (Fin n))) (f : BooleanFunction n) :=
  (∃ A, A.Nonempty ∧ f = positive A) ∨
  ∃ A, (∃ B ∈ F, B ⊆ A) ∧ f = term A

theorem clean_input (F : Finset (Finset (Fin n))) (i : Fin n) : Clean F (fun x => x i) :=
  .inl ⟨{i},singleton_nonempty _,by funext x; simp [positive]⟩

theorem clean_goal (hf : f ∈ goals F) : Clean F f := by
  obtain ⟨A,ha,rfl⟩ := hf
  exact .inr ⟨A,⟨A,ha,subset_refl _⟩,rfl⟩

theorem Clean.pos (h : Clean F f) (e : f (test n).base = true) :
    ∃ A, A.Nonempty ∧ f = positive A := by
  rcases h with ha|⟨A,_,rfl⟩
  · exact ha
  simp [term,positive,test] at e

theorem Clean.neg (h : Clean F f) (e : f (test n).base = false) :
    ∃ A, (∃ B ∈ F, B ⊆ A) ∧ f = term A := by
  rcases h with ⟨A,_,rfl⟩|ha
  · simp [positive,test] at e
  exact ha

theorem positive_union (A B : Finset (Fin n)) :
    (fun z => positive A z && positive B z) = positive (A ∪ B) := by
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [positive,Finset.forall_mem_union,Bool.and_eq_true,decide_eq_true_eq]

theorem term_union (A B : Finset (Fin n)) :
    (fun z => term A z || term B z) = term (A ∪ B) := by
  funext z
  rw [term,term,term,← positive_union]
  simp

theorem covered_and (hf : f ∈ S) (hg : g ∈ S) (pf : Clean F f) (pg : Clean F g)
    (hh : ¬ Clean F (fun z => f z && g z)) :
    Covered (test n) S (fun z => f z && g z) := by
  right
  cases ef : f (test n).base with
  | false =>
    refine ⟨f,hf,fun i hi => Screen.mem_active.mpr fun he => Screen.mem_active.mp hi ?_⟩
    simp [he,ef]
  | true =>
    cases eg : g (test n).base with
    | false =>
      refine ⟨g,hg,fun i hi => Screen.mem_active.mpr fun he => Screen.mem_active.mp hi ?_⟩
      simp [he,eg]
    | true =>
      obtain ⟨A,ha,rfl⟩ := pf.pos ef
      obtain ⟨B,_,rfl⟩ := pg.pos eg
      exact (hh (.inl ⟨A ∪ B,ha.mono subset_union_left,positive_union A B⟩)).elim

theorem covered_or (hf : f ∈ S) (hg : g ∈ S) (pf : Clean F f) (pg : Clean F g)
    (hh : ¬ Clean F (fun z => f z || g z)) :
    Covered (test n) S (fun z => f z || g z) := by
  right
  cases ef : f (test n).base with
  | true =>
    refine ⟨f,hf,fun i hi => Screen.mem_active.mpr fun he => Screen.mem_active.mp hi ?_⟩
    simp [he,ef]
  | false =>
    cases eg : g (test n).base with
    | true =>
      refine ⟨g,hg,fun i hi => Screen.mem_active.mpr fun he => Screen.mem_active.mp hi ?_⟩
      simp [he,eg]
    | false =>
      obtain ⟨A,⟨C,hc,he⟩,rfl⟩ := pf.neg ef
      obtain ⟨B,_,rfl⟩ := pg.neg eg
      exact (hh (.inr ⟨A ∪ B,⟨C,hc,he.trans subset_union_left⟩,term_union A B⟩)).elim

theorem covered_first (hp : ∀ f ∈ S, Clean F f) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S)
    (hh : ¬ Clean F (applyGate o v)) : Covered (test n) S (applyGate o v) := by
  cases o with
  | const b =>
    left
    change (test n).active (fun _ => b) = ∅
    ext; simp
  | not =>
    exact .inr ⟨v 0,hv 0,fun i hi => Screen.mem_active.mpr fun he =>
      Screen.mem_active.mp hi (congrArg Bool.not he)⟩
  | and => exact covered_and (hv 0) (hv 1) (hp _ (hv 0)) (hp _ (hv 1)) hh
  | or => exact covered_or (hv 0) (hv 1) (hp _ (hv 0)) (hp _ (hv 1)) hh

end QGCT.Gap.Library.Arc.Products
