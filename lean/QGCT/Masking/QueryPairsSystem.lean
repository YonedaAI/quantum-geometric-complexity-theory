module

public import QGCT.Masking.QueryPairsChain

/-!
# Chains of translation-invariant coefficient functions

At direction list L, the coefficient is a function on tuples which
is invariant under all independent switches by entries of L.
A boundary has the same invariance. Prepending a direction requires
invariance in that one additional direction.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open scoped Classical

namespace Coherent.Pairs

open Chain

abbrev Dir (n : ℕ) := {a : BitString n // a ≠ origin n}

abbrev System (n k : ℕ) := Tuple n k → Chain (Dir n)

variable {n k : ℕ} {F G : System n k}

def Stable (F : System n k) :=
  ∀ L, ∀ a ∈ L, ∀ e x, F (move a.val e x) L = F x L

def Cycle (F : System n k) := ∀ x, boundary (F x) = 0

def Avoids (F : System n k) (E : Finset (Fin k × Fin k)) :=
  ∀ x, ∀ p ∈ E, x p.1 = x p.2 → F x = 0

def Exact (n : ℕ) (E : Finset (Fin k × Fin k)) :=
  ∀ F : System n k, Stable F → Avoids F E → Cycle F →
    ∃ G : System n k, Stable G ∧ Avoids G E ∧ ∀ x, boundary (G x) = F x

theorem Stable.sub (h : Stable F) (h' : Stable G) : Stable (fun x => F x - G x) := by
  intro L a ha e x
  simp only [sub_apply,h L a ha,h' L a ha]

theorem Stable.scale (h : Stable F) (z : ℂ) : Stable (fun x => z • F x) := by
  intro L a ha e x
  simp only [smul_apply,h L a ha]

theorem chain_sum {ι D : Type*} (S : Finset ι) (Z : ι → Chain D) (L : List D) :
    (∑ i ∈ S, Z i) L = ∑ i ∈ S, Z i L := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [ha,ih]

theorem Stable.total {ι : Type*} [Fintype ι] {G : ι → System n k} (h : ∀ i, Stable (G i)) :
    Stable (fun x => ∑ i, G i x) := by
  intro L a ha e x
  simp only [chain_sum]
  exact sum_congr rfl (fun i _ => h i L a ha e x)

theorem Stable.bound (h : Stable F) : Stable (fun x => boundary (F x)) := by
  intro L a ha e x
  exact agrees (a := a) (fun T ht => h T a ht e x) L ha

theorem Stable.cone (h : Stable F) (a : Dir n)
    (ha : ∀ e x, F (move a.val e x) = F x) : Stable (fun x => prepend a (F x)) := by
  intro L b hb e x
  cases L with
  | nil => simp
  | cons d L =>
    rw [prepend_cons,prepend_cons]
    split
    · subst d
      rcases List.mem_cons.mp hb with rfl|hb
      · rw [ha]
      exact h L b hb e x
    rfl

end Coherent.Pairs

end QGCT.Masking
