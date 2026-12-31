module

public import QGCT.Consistency.Consensus

/-!
# Polynomial languages closed under any fixed finite number of levels

Degree counts the number of ternary clauses in width at most
three. For each fixed cap the language agreeing with SAT through
that cap, and rejecting outside it, is polynomial. The proof
uses the certified binary reference and closure under a pair of
fixed input substitutions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Faces

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

open Cslib.Complexity.UniformDiagonalization QGCT.Consistency.Benchmark

variable {A B C : Clause ℕ} {φ ψ ρ s t : Formula} {u v w : Term} {τ : ℕ → Bool}


def low (φ : Formula) := φ.filter fun C => decide (C.length ≤ 2)

def high (φ : Formula) := φ.filter fun C => !decide (C.length ≤ 2)

def narrow (φ : Formula) := φ.all fun C => decide (C.length ≤ 3)

def within (k : ℕ) (φ : Formula) := narrow φ = true ∧ (high φ).length ≤ k

def level (k : ℕ) : Set Word := {x | within k (formula x) ∧ x ∈ Prefix.sat.language}

def replace (g : Clause ℕ → Clause ℕ) (φ : Formula) :=
  low φ ++ ((high φ).take 1).map g ++ (high φ).drop 1

def left (φ : Formula) := replace (fun C => C.drop 1) φ

def right (φ : Formula) := replace (fun C => C.take 1 ++ C.drop 2) φ

theorem first_poly : ComputableInPolyTime left encCNF encCNF := by
  fun_prop [left,replace,low,high]

theorem second_poly : ComputableInPolyTime right encCNF encCNF := by
  fun_prop [right,replace,low,high]

theorem narrow_poly : ComputableInPolyTime narrow encCNF encBool := by fun_prop [narrow]

theorem narrow_iff : narrow φ = true ↔ ∀ C ∈ φ, C.length ≤ 3 := by simp [narrow]

theorem high_iff : C ∈ high φ ↔ C ∈ φ ∧ 2 < C.length := by simp [high]

theorem low_iff : C ∈ low φ ↔ C ∈ φ ∧ C.length ≤ 2 := by simp [low]

theorem high_low (φ : Formula) : high (low φ) = [] := by
  induction φ with
  | nil => rfl
  | cons C φ ih =>
    by_cases he : C.length ≤ 2 <;> simp [high,low,he] at ih ⊢

theorem high_three (h : narrow φ = true) (hc : C ∈ high φ) : C.length = 3 := by
  have hv := high_iff.mp hc
  have := narrow_iff.mp h C hv.1
  omega

theorem replace_shape (h : narrow φ = true) {g : Clause ℕ → Clause ℕ}
    (hg : ∀ C : Clause ℕ, C.length = 3 → (g C).length = 2) :
    narrow (replace g φ) = true ∧ (high (replace g φ)).length = (high φ).length-1 := by
  have ha (C) (hc : C ∈ ((high φ).take 1).map g) : (C : Clause ℕ).length = 2 := by
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hc
    exact hg _ (high_three h (List.mem_of_mem_take hA))
  have hb (C) (hc : C ∈ (high φ).drop 1) : (C : Clause ℕ).length = 3 :=
    high_three h (List.mem_of_mem_drop hc)
  constructor
  · apply narrow_iff.mpr
    intro C hc
    simp only [replace,List.mem_append] at hc
    rcases hc with (hh|hh)|hh
    · exact (low_iff.mp hh).2.trans (by decide)
    · rw [ha C hh]; decide
    exact (hb C hh).le
  have he : high (((high φ).take 1).map g) = [] := by
    cases hh : high φ with
    | nil => rfl
    | cons C s =>
      have ht := hg _ (high_three h (C := C) (by rw [hh]; simp))
      simp [high,ht]
  have hv : high ((high φ).drop 1) = (high φ).drop 1 :=
    List.filter_eq_self.mpr fun C hc => by simp [hb C hc]
  have ht (s t : Formula) : high (s ++ t) = high s ++ high t := List.filter_append _ _
  rw [replace,ht,ht,high_low,he,hv,List.nil_append,List.nil_append,List.length_drop]

theorem shapes (h : narrow φ = true) :
    (within k (left φ) ↔ (high φ).length ≤ k+1) ∧
    (within k (right φ) ↔ (high φ).length ≤ k+1) := by
  have hl := replace_shape (g := fun C => C.drop 1) h (fun _ he => by simp [he])
  have hr := replace_shape (g := fun C => C.take 1 ++ C.drop 2) h (fun _ he => by simp [he])
  simp only [within,left,right,hl.1,hr.1,hl.2,hr.2,true_and]
  omega

theorem low_high (φ : Formula) :
    encCNF (low φ ++ high φ) ∈ Prefix.sat.language ↔ encCNF φ ∈ Prefix.sat.language := by
  have hh : (low φ ++ high φ).Perm φ := List.filter_append_perm _ _
  rw [semantics,semantics,decode,decode]
  exact exists_congr fun _ => by simp only [CNF.eval_eq_true_iff,hh.mem_iff]

theorem split (h : narrow φ = true) :
    encCNF φ ∈ Prefix.sat.language ↔
      encCNF (left φ) ∈ Prefix.sat.language ∨ encCNF (right φ) ∈ Prefix.sat.language := by
  rw [← low_high φ]
  unfold left right replace
  cases he : high φ with
  | nil => simp
  | cons C t =>
    obtain ⟨u,v,w,rfl⟩ := Width.three (high_three h (C := C) (by rw [he]; simp))
    change _ ↔ encCNF (low φ ++ [[v,w]] ++ t) ∈ Prefix.sat.language ∨
      encCNF (low φ ++ [[u,w]] ++ t) ∈ Prefix.sat.language
    simpa using (canonical (low φ) t u v [w]).correct

end QGCT.Consistency.Faces
