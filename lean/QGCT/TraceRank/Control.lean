module

public import QGCT.TraceRank.Graph

/-!
# A linear Boolean circuit versus exponential paired-trace cost
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.TraceRank

variable {X Y : Type*} {f g : X → Y → ℂ} {k l : ℕ}
open Langlands.Arithmetic Alignment Pairing

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
variable {n m : ℕ}

def left (x : BitString (n+n)) : BitString n := fun i => x (Fin.castAdd n i)
def right (x : BitString (n+n)) : BitString n := fun i => x (Fin.natAdd n i)
def distinct (x : BitString (n+n)) := decide (left x ≠ right x)

theorem easy (n : ℕ) :
    complexity interpretation (single (distinct (n := n))) ≤ n*5+1 := by
  let f (i : Fin n) (x : BitString (n+n)) := left x i ^^ right x i
  have h (i : Fin n) (_ : i ∈ univ) :
      Synthesis interpretation (inputs (n+n)) {f i} 4 := by
    exact (Synthesis.of_mem (s := inputs _) (f := fun x => left x i) ⟨_,rfl⟩).xor
      (Synthesis.of_mem (s := inputs _) (f := fun x => right x i) ⟨_,rfl⟩)
  obtain ⟨g,hg,hs⟩ := Synthesis.exists_exists_mem univ f (m := n) (by simp) h
  refine (hs.congr_iff (g := distinct) ?_).complexity_le
  intro x
  rw [hg,distinct,decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,hi⟩ e
    simp [f,e] at hi
  · intro he
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    refine ⟨i,mem_univ _,?_⟩
    unfold f
    cases hl : left x i <;> cases hr : right x i <;> simp_all

def instanceTable (x : BitString (m*m+m*m)) := tableOf (left x) (right x)

theorem direct (x : BitString (m*m+m*m)) :
    (∃ i, instanceTable x i = true) ↔ distinct x = true := by
  rw [instanceTable,accepted,distinct,decide_eq_true_eq]

attribute [local instance high] labelDec

/-- Arbitrary probes, coefficients and offset depending on m are allowed. -/
def Reconstructs (m : ℕ) (T : Finset (Finset (Label m))) (c : Finset (Label m) → ℂ)
    (b : ℂ) : Prop :=
  ∀ x : BitString (m*m+m*m),
    b + ∑ S ∈ T, c S * tracePair ⊥ (instanceTable x) S =
      if distinct x then 1 else 0

theorem exponential {T : Finset (Finset (Label m))} {c : Finset (Label m) → ℂ} {b : ℂ}
    (h : Reconstructs m T c b) :
    2^(m*m) ≤ 1 + T.card * ((m * 2^m)*4) := by
  have ht := linear_width (⊥ : Label m) T (fun S => -c S) (1-b) graph graph
  have H : Width (fun x y : BitString (m*m) => if x = y then 1 else 0)
      (1 + T.card * ((rows (⊥ : Label m)).card * 4)) := by
    refine ht.replace ?_
    intro x y
    have hl : left (Fin.append x y) = x := funext (Fin.append_left x y)
    have hr : right (Fin.append x y) = y := funext (Fin.append_right x y)
    have he := h (Fin.append x y)
    simp only [instanceTable,distinct,hl,hr,tableOf,decide_eq_true_eq] at he
    simp only [affine,neg_mul,sum_neg_distrib]
    by_cases hxy : x = y
    · simp only [hxy,ne_eq, not_true_eq_false, ↓reduceIte] at he ⊢
      linear_combination -he
    · simp only [hxy,ne_eq,not_false_eq_true,↓reduceIte] at he ⊢
      linear_combination -he
  simpa [rows_size,BitString] using identity H

theorem separation (m : ℕ) :
    (∀ x : BitString (m*m+m*m), instanceTable x ⊥ = false ∧
      Phase.count (instanceTable x) ≤ 2*m ∧
      ((∃ i, instanceTable x i = true) ↔ distinct x = true)) ∧
    complexity interpretation (single (distinct (n := m*m))) ≤ (m*m)*5+1 ∧
    ∀ T c b, Reconstructs m T c b → 2^(m*m) ≤ 1 + T.card * ((m * 2^m)*4) :=
  ⟨fun x => ⟨empty_root _ _,few _ _,direct x⟩,easy _,fun _ _ _ h => exponential h⟩
end QGCT.TraceRank
