module

public import QGCT.Cycles.SatCloudFive

/-!
# Every successful guarded pin spends all five controls

The first clause retains at most one literal through every early
outer truncation. A control off forces the default negative sign
and a short address, contradicting the initial guard assignment.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Census

namespace Marginal
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

def item (x : Word) := lit (undelimit (undelimit x))

def bad (a : ℕ) (x : Word) := (item x).1 < 2^a ∧ (item x).2 = false

theorem simple (u : BitString d) (j : ℕ) (v w y : Word) (z : Bool) :
    dropDelimited (undelimit (release u j v w z ++ y)) = [] := by
  induction v generalizing j with
  | nil => rw [release,pin,undelimit_delimit_append,← List.append_nil (delimit _),dropDelimited_delimit_append]
  | cons b v ih =>
    rw [release,List.append_assoc]
    cases h₀ : switches u j
    · rfl
    cases h₁ : switches u (j+1)
    · rfl
    cases h₂ : switches u (j+2)
    · rfl
    cases h₃ : switches u (j+3)
    · rfl
    exact ih (j+5)

theorem segment_item (b : Bool) (x : Word) :
    item (segment true true true true true b ++ x) =
      (Nat.bit b (item x).1,(item x).2) := by
  simp only [item,segment,Bool.true_and,List.cons_append,List.nil_append,
    undelimit_true_cons_cons,lit,Decoder.pair,Decoder.nat,Decoder.bool,
    dropDelimited_true_cons_cons,ofBits,List.foldr_cons]

theorem bad_bit (b : Bool) (h : bad a x) :
    bad (a+1) (segment true true true true true b ++ x) := by
  rw [bad,segment_item,Nat.bit_val,pow_succ]
  have hh := h.1
  refine ⟨?_,h.2⟩
  cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem segment_bad (p q r s t b : Bool) (x : Word) (a : ℕ)
    (h : ¬ (p=true ∧ q=true ∧ r=true ∧ s=true ∧ t=true)) :
    bad a (segment p q r s t b ++ x) := by
  have he : item (segment p q r s t b ++ x) = (0,false) := by
    cases p
    · rfl
    cases q
    · rfl
    cases r
    · cases t <;> rfl
    cases s
    · cases t <;> rfl
    cases t
    · rfl
    exact (h ⟨rfl,rfl,rfl,rfl,rfl⟩).elim
  rw [bad,he]
  exact ⟨by change 0 < 2^a;positivity,rfl⟩

theorem bad_release (u : BitString d) (j : ℕ) (v w y : Word) (z : Bool)
    (h : ¬valid u j (5*v.length)) : bad v.length (release u j v w z ++ y) := by
  induction v generalizing j with
  | nil => exact (h (fun i h₁ h₂ => by simp at h₂;omega)).elim
  | cons b v ih =>
    rw [List.length_cons] at h ⊢
    rw [release,List.append_assoc]
    by_cases he : switches u j = true ∧ switches u (j+1) = true ∧ switches u (j+2) = true ∧
        switches u (j+3) = true ∧ switches u (j+4) = true
    · obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := he
      rw [h₀,h₁,h₂,h₃,h₄]
      apply bad_bit
      apply ih
      intro htail
      apply h
      intro i hi hi'
      rcases show i=j ∨ i=j+1 ∨ i=j+2 ∨ i=j+3 ∨ i=j+4 ∨ j+5 ≤ i by omega with
        rfl|rfl|rfl|rfl|rfl|he
      · exact h₀
      · exact h₁
      · exact h₂
      · exact h₃
      · exact h₄
      exact htail _ he (by omega)
    exact segment_bad _ _ _ _ _ _ _ _ he

theorem forced_controls {u : BitString d} {v w : Word} {z : Bool} {τ : ℕ → Bool}
    (hh : stable v.length τ)
    (he : CNF.eval τ (formula (release u j v w z ++ y)) = true) :
    valid u j (5*v.length) := by
  by_contra h
  let x := release u j v w z ++ y
  have ht : bad v.length x := bad_release u j v w y z h
  have hc : Clause.eval τ (clause (undelimit x)) = true := by
    refine List.all_eq_true.mp he _ ?_
    rw [parse,frames_of_ne_nil (release_nonempty u j v w y z),List.map_cons]
    exact List.mem_cons_self
  have hs : dropDelimited (undelimit x) = [] := simple ..
  have hn : undelimit x ≠ [] := fun h => by
    rw [h,clause,frames_nil] at hc
    contradiction
  rw [clause,frames_of_ne_nil hn,hs,frames_nil,List.map_cons,List.map_nil] at hc
  have hl : Literal.eval τ (item x) = true := by
    simpa only [Clause.eval,List.any_cons,List.any_nil,Bool.or_false,item] using hc
  rw [Literal.eval,hh _ ht.1,ht.2] at hl
  contradiction


end Marginal

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
