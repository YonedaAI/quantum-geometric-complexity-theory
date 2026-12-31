module

public import QGCT.Uniform.Detector

/-!
# Length sectors reserved for exponential-time tests

Idle sectors can meet a stronger condition. The two selected words
agree on the first n members of an arbitrary computable presentation,
even if its languages need exponential time.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open QGCT.Uniform.Search Filter Cslib
open scoped Classical

namespace QGCT.Uniform.Level

abbrev ListOfTests := ℕ × Word → Bool

def standby (F : ListOfTests) (n : ℕ) (z : Edge) :=
  twin n 0 z ∧ ∀ i < n, F (i,z.1) = F (i,z.2)

theorem standby_exists (F : ListOfTests) (n : ℕ) : ∃ z, standby F n z := by
  let ans (x : Fin (n+1) → Bool) : Fin n → Bool := fun i => F (i,List.ofFn x)
  have hc : Fintype.card (Fin n → Bool) < Fintype.card (Fin (n+1) → Bool) := by
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)
  have hn : ¬Function.Injective ans := fun hi =>
    hc.not_ge (Fintype.card_le_of_injective ans hi)
  obtain ⟨x,y,he,hd⟩ := Function.not_injective_iff.mp hn
  exact ⟨(List.ofFn x,List.ofFn y),⟨List.length_ofFn,List.length_ofFn,
    fun hh => hd (List.ofFn_injective hh),fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩,
    fun i hi => congrFun he ⟨i,hi⟩⟩

variable {F : ListOfTests} {R : Request} {a : ℕ → ℕ}

theorem standby_effective (hf : Computable F) : ComputablePred (Function.uncurry (standby F)) := by
  have hm : ComputablePred (Function.uncurry (fun (z : ℕ × Edge) (i : ℕ) =>
      F (i,z.2.1) = F (i,z.2.2))) := by
    have hz := Computable.snd.comp (Computable.fst (α := ℕ × Edge) (β := ℕ))
    exact ComputablePred.eq (hf.comp (Computable.snd.pair (Computable.fst.comp hz)))
      (hf.comp (Computable.snd.pair (Computable.snd.comp hz)))
  exact ForMathlib.ComputablePred.and
    (twin_effective.comp ((Computable.fst.pair (Computable.const 0)).pair Computable.snd))
    (ComputablePred.forall_lt hm Computable.fst)

def validAt (F : ListOfTests) (R : Request) (a : ℕ → ℕ) (n : ℕ) (z : Edge) :=
  (a n ≤ n ∧ fits R (n,a n) z) ∨ (n < a n ∧ standby F n z)

theorem chooseAt (hF : Computable F) (hR : ComputablePred R) (ha : Computable a)
    (hs : ∀ n, a n ≤ n → available R (n,a n)) :
    ∃ g : ℕ → Edge, Computable g ∧ ∀ n, validAt F R a n (g n) := by
  apply Search.choice
  · have hl : Computable (fun z : ℕ × Edge => a z.1) := ha.comp Computable.fst
    exact (ForMathlib.ComputablePred.and (ComputablePred.nat_le hl Computable.fst)
      ((fits_effective R hR).comp ((Computable.fst.pair hl).pair Computable.snd))).or
      (ForMathlib.ComputablePred.and (ComputablePred.nat_lt Computable.fst hl)
        (standby_effective hF))
  intro n
  rcases le_or_gt (a n) n with h|h
  · obtain ⟨z,hz⟩ := hs n h
    exact ⟨z,Or.inl ⟨h,hz⟩⟩
  obtain ⟨z,hz⟩ := standby_exists F n
  exact ⟨z,Or.inr ⟨h,hz⟩⟩

theorem validAt.base_case {n : ℕ} {z : Edge} (h : validAt F R a n z) :
    valid (fun _ => True) (fun _ => 0) n z := by
  refine Or.inl ⟨Nat.zero_le _,?_,trivial⟩
  rcases h with ⟨_,⟨h₁,h₂,h₃,_⟩,_⟩|⟨_,h'⟩
  · exact ⟨h₁,h₂,h₃,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  exact h'.1

end QGCT.Uniform.Level
