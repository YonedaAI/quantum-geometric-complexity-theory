module

public import QGCT.Uniform.Priority
public import QGCT.Uniform.Disjoint

/-!
# Computable selection within a single length

Two distinct strings of length n+1 must give the same answers to the
first n polynomial-time tests. A fresh such pair is therefore always
available when no request is selected.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Filter QGCT.Uniform.Search
open scoped Classical

namespace QGCT.Uniform.Level

def words : ℕ → List Word
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

@[simp] theorem mem_words {x : Word} {n : ℕ} : x ∈ words n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [words]
  | succ n ih =>
    cases x with
    | nil => simp [words]
    | cons b x => cases b <;> simp [words,ih]

theorem words_effective : Computable words := by
  have hm (b : Bool) : Primrec (fun l : List Word => l.map (b :: ·)) :=
    Primrec.list_map Primrec.id (Primrec.list_cons.comp (Primrec.const b) Primrec.snd).to₂
  have hs : Computable₂ (fun (_ : ℕ) (s : ℕ × List Word) =>
      s.2.map (false :: ·) ++ s.2.map (true :: ·)) :=
    ((Primrec.list_append.comp (hm false) (hm true)).to_comp.comp
      (Computable.snd.comp Computable.snd)).to₂
  apply (Computable.nat_rec Computable.id (Computable.const [[]]) hs).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words]
    exact congrArg (fun l : List Word => l.map (false :: ·) ++ l.map (true :: ·)) ih

/-- Distinct length n+1 words, indistinguishable by the first k tests. -/
def twin (n k : ℕ) (z : Edge) :=
  z.1.length = n+1 ∧ z.2.length = n+1 ∧ z.1 ≠ z.2 ∧ Same base k z.1 z.2

theorem twin_effective :
    ComputablePred (Function.uncurry (fun s : Stage => twin s.1 s.2)) := by
  have hl : Computable (fun z : Candidate => z.2.1) := Computable.fst.comp Computable.snd
  have hr : Computable (fun z : Candidate => z.2.2) := Computable.snd.comp Computable.snd
  have ht : Computable (fun z : Candidate => z.1.1 + 1) :=
    Primrec.succ.to_comp.comp (Computable.fst.comp Computable.fst)
  apply ForMathlib.ComputablePred.and (ComputablePred.eq (Primrec.list_length.to_comp.comp hl) ht)
  apply ForMathlib.ComputablePred.and (ComputablePred.eq (Primrec.list_length.to_comp.comp hr) ht)
  apply ForMathlib.ComputablePred.and (ComputablePred.eq hl hr).not
  exact coherent_effective.comp (((Computable.snd.comp Computable.fst).pair
    (Computable.const 0)).pair Computable.snd)

theorem twins (n : ℕ) : ∃ z, twin n n z := by
  let response (x : Fin (n+1) → Bool) : Fin n → Bool :=
    fun i => decide (List.ofFn x ∈ base i)
  have hc : Fintype.card (Fin n → Bool) < Fintype.card (Fin (n+1) → Bool) := by
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)
  have hni : ¬Function.Injective response := fun hi =>
    hc.not_ge (Fintype.card_le_of_injective response hi)
  obtain ⟨x,y,he,hn⟩ := Function.not_injective_iff.mp hni
  refine ⟨(List.ofFn x,List.ofFn y),List.length_ofFn,List.length_ofFn,
    fun h => hn (List.ofFn_injective h),fun i hi => ?_⟩
  simpa [response] using congrFun he ⟨i,hi⟩

abbrev Request := ℕ × Edge → Prop
variable (R : Request)

/-- Repeated requests for each relation, with increasing numbers of tests. -/
def fits (s : Stage) (z : Edge) := twin s.1 s.2 z ∧ R (s.2.unpair.1,z)
def available (s : Stage) := ∃ z, fits R s z

theorem fits_effective (hR : ComputablePred R) : ComputablePred (Function.uncurry (fits R)) :=
  ForMathlib.ComputablePred.and twin_effective (hR.comp
    ((Computable.fst.comp (Primrec.unpair.to_comp.comp
      (Computable.snd.comp Computable.fst))).pair Computable.snd))

theorem available_effective (hR : ComputablePred R) : ComputablePred (available R) := by
  have h : ComputablePred (Function.uncurry (fun (p : Stage × Word) y =>
      fits R p.1 (p.2,y))) := (fits_effective R hR).comp ((Computable.fst.comp Computable.fst).pair
        ((Computable.snd.comp Computable.fst).pair Computable.snd))
  have hw : Computable (fun s : Stage => words (s.1+1)) :=
    words_effective.comp (Primrec.succ.to_comp.comp Computable.fst)
  have hy : ComputablePred (Function.uncurry (fun s x =>
      ∃ y ∈ words (s.1+1), fits R s (x,y))) :=
    ComputablePred.exists_mem_list h (hw.comp Computable.fst)
  apply (ComputablePred.exists_mem_list hy hw).of_eq
  intro s
  constructor
  · rintro ⟨x,_,y,_,hxy⟩
    exact ⟨(x,y),hxy⟩
  rintro ⟨⟨x,y⟩,hxy⟩
  exact ⟨x,mem_words.mpr hxy.1.1,y,mem_words.mpr hxy.1.2.1,hxy⟩

end QGCT.Uniform.Level
