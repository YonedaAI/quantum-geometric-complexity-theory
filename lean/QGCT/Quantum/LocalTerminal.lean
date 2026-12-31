module

public import QGCT.Quantum.LocalCounts

/-!
# Surviving repeated inputs at termination

An input still appearing in another piece can remove at most one
ordinary leaf of the current piece, if three-leaf savings have been
exhausted. It cannot remove a protected mask. A literal in that class
forces its parent by one choice of sign. Its sibling can therefore
contain only boundary leaves. The induction charges these leaves once.
-/

@[expose] public section

open Finset Cslib Cslib.Circuits

namespace QGCT.Quantum.Scope

variable {n g : ℕ} {S M : Finset (Fin n)}

def Alone (M : Finset (Fin n)) (p : Piece n g) : Prop :=
  ∃ i ∈ M, ∃ s, p = .live (.lit (.input i) s)

def Stable (S M : Finset (Fin n)) (p : Piece n g) : Prop :=
  ∀ i ∈ M, ∀ b,
    p.tally (weight Sᶜ) ≤ (p.replace (pin i b)).tally (weight Sᶜ) + 1 ∧
    p.tally (weight S) ≤ (p.replace (pin i b)).tally (weight S)

private lemma stable_children {c : Bool} {l r : Tree (Wire n g)}
    (h : Stable S M (.live (.node c l r))) :
    Stable S M (.live l) ∧ Stable S M (.live r) := by
  have aux (i) (hi : i ∈ M) (b : Bool) (w : Wire n g → ℕ) (k : ℕ)
      (hh : l.tally w + r.tally w ≤
        (Term.join c (l.replace (pin i b)) (r.replace (pin i b))).tally w + k) :
      l.tally w ≤ (l.replace (pin i b)).tally w + k ∧
      r.tally w ≤ (r.replace (pin i b)).tally w + k := by
    have h₁ := Term.tally_join c (l.replace (pin i b)) (r.replace (pin i b)) w
    have h₂ : (l.replace (pin i b)).tally w ≤ l.tally w := Term.tally_replace _ (.live l) _
    have h₃ : (r.replace (pin i b)).tally w ≤ r.tally w := Term.tally_replace _ (.live r) _
    omega
  constructor
  · intro i hi b
    exact ⟨(aux i hi b (weight Sᶜ) 1 (h i hi b).1).1,
      (aux i hi b (weight S) 0 (h i hi b).2).1⟩
  intro i hi b
  exact ⟨(aux i hi b (weight Sᶜ) 1 (h i hi b).1).2,
    (aux i hi b (weight S) 0 (h i hi b).2).2⟩

private lemma leaf_positive (S : Finset (Fin n)) (p : Tree (Wire n g)) :
    0 < p.tally (weight Sᶜ) + p.tally (weight S) + p.tally boundary := by
  induction p with
  | lit a s =>
    cases a with
    | gate => simp [Tree.tally,weight,boundary]
    | input i => by_cases h : i ∈ S <;> simp [Tree.tally,weight,boundary,h]
  | node c l r hl hr => simp only [Tree.tally]; omega

private lemma forced {l r : Tree (Wire n g)} (c : Bool)
    (h : Alone M (.live l) ∨ Alone M (.live r)) :
    ∃ i ∈ M, ∃ b, (Term.live (.node c l r)).replace (pin i b) = .const c := by
  rcases h with ⟨i,hi,s,h⟩ | ⟨i,hi,s,h⟩
  · cases h
    refine ⟨i,hi,signed s c,?_⟩
    cases s <;> simp [Term.replace,Tree.replace,pin,signed]
  cases h
  refine ⟨i,hi,signed s c,?_⟩
  cases s <;> simp [Term.replace,Tree.replace,pin,signed]

open Classical in
theorem terminal (p : Piece n g) (hd : Disjoint M S) (hs : Stable S M p) :
    p.tally (weight M) ≤ p.tally boundary + (if Alone M p then 1 else 0) := by
  cases p with
  | const => simp [Term.tally]
  | live p =>
    induction p with
    | lit a s =>
      cases a with
      | gate => simp [Term.tally,Tree.tally,weight]
      | input i =>
        by_cases hi : i ∈ M
        · simp [Term.tally,Tree.tally,weight,boundary,hi,
            show Alone M (.live (.lit (.input i : Wire n g) s)) from ⟨i,hi,s,rfl⟩]
        simp [Term.tally,Tree.tally,weight,hi]
    | node c l r hl hr =>
      by_cases hm : Alone M (.live l) ∨ Alone M (.live r)
      · obtain ⟨i,hi,b,hb⟩ := forced c hm
        have ht := hs i hi b
        rw [hb] at ht
        have h₁ := leaf_positive S l
        have h₂ := leaf_positive S r
        have h₃ : (Term.live (.node c l r)).tally (weight M) ≤
            (Term.live (.node c l r)).tally (weight Sᶜ) := by
          apply Term.tally_mono
          intro a
          cases a with
          | gate => exact le_rfl
          | input i =>
            by_cases hi : i ∈ M
            · simp [weight,hi,disjoint_left.mp hd hi]
            simp [weight,hi]
        simp only [Term.tally,Tree.tally] at ht h₃ ⊢
        omega
      obtain ⟨h₁,h₂⟩ := stable_children hs
      have h := Nat.add_le_add (hl h₁) (hr h₂)
      simp only [ite_eq_right (not_or.mp hm).1,ite_eq_right (not_or.mp hm).2,add_zero] at h
      exact h.trans (Nat.le_add_right _ _)

end QGCT.Quantum.Scope
