module

public import QGCT.Quantum.CompleteCrossing
public import QGCT.Quantum.UniversalIndex

/-!
# A complete block factors the Hamiltonicity predicate

When A and B cover the vertices and the entire block A × B is present,
acceptance is the conjunction of two relaxations. The first ignores
all columns in B. The second ignores all rows in A. In particular a
two-bit indexed table cannot use just columns in B for data and just
rows in A for the address.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics

namespace QGCT.Quantum.CompleteCrossing

variable {m : ℕ} {A B : Finset (Fin m)} {x y z : BitString (m*m)}

def Full (A B : Finset (Fin m)) (x : BitString (m*m)) : Prop :=
  ∀ p ∈ A, ∀ q ∈ B, x (finProdFinEquiv (p,q)) = true

def columns (B : Finset (Fin m)) (x : BitString (m*m)) : BitString (m*m) :=
  fun e => if (finProdFinEquiv.symm e).2 ∈ B then true else x e

def rows (A : Finset (Fin m)) (x : BitString (m*m)) : BitString (m*m) :=
  fun e => if (finProdFinEquiv.symm e).1 ∈ A then true else x e

lemma relax (A B : Finset (Fin m)) (hx : directedHamiltonian m x = true) :
    directedHamiltonian m (columns B x) = true ∧ directedHamiltonian m (rows A x) = true := by
  obtain ⟨π,hπ,he⟩ := directedHamiltonian_iff.mp hx
  exact ⟨directedHamiltonian_iff.mpr ⟨π,hπ,fun i => by simp [columns,he]⟩,
    directedHamiltonian_iff.mpr ⟨π,hπ,fun i => by simp [rows,he]⟩⟩

theorem factorization (hu : A ∪ B = univ) (hf : Full A B x) :
    directedHamiltonian m x =
      (directedHamiltonian m (columns B x) && directedHamiltonian m (rows A x)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true]
  refine ⟨relax A B,?_⟩
  rintro ⟨h₁,h₂⟩
  by_cases ha : A.Nonempty
  swap
  · rwa [show rows A x = x by funext e; simp [rows,not_nonempty_iff_eq_empty.mp ha]] at h₂
  by_cases hb : B.Nonempty
  swap
  · rwa [show columns B x = x by funext e; simp [columns,not_nonempty_iff_eq_empty.mp hb]] at h₁
  obtain ⟨π,hπ,he⟩ := directedHamiltonian_iff.mp h₁
  obtain ⟨σ,hσ,he'⟩ := directedHamiltonian_iff.mp h₂
  obtain ⟨ρ,hρ,hr⟩ := tour ha hb hu hπ hσ
  refine directedHamiltonian_iff.mpr ⟨ρ,hρ,fun i => ?_⟩
  rcases hr i with ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩
  · exact hf _ h _ h'
  · simpa [columns,h',h] using he i
  · simpa [rows,h',h] using he' i

theorem rectangular (hu : A ∪ B = univ) (hf : Full A B x)
    (hy : directedHamiltonian m y = true) (hz : directedHamiltonian m z = true)
    (hcol : ∀ e : Fin (m*m), (finProdFinEquiv.symm e).2 ∉ B → x e = y e)
    (hrow : ∀ e : Fin (m*m), (finProdFinEquiv.symm e).1 ∉ A → x e = z e) :
    directedHamiltonian m x = true := by
  have hc : columns B x = columns B y := by
    funext e
    unfold columns
    split
    · rfl
    · exact hcol _ (by assumption)
  have hr : rows A x = rows A z := by
    funext e
    unfold rows
    split
    · rfl
    · exact hrow _ (by assumption)
  rw [factorization hu hf,hc,hr,(relax A B hy).1,(relax A B hz).2]
  rfl

theorem excludes_index {J : Type} {ι : J → Fin (m*m)} {L S : Finset (Fin (m*m))}
    (hu : A ∪ B = univ) (T : Access.Family (directedHamiltonian m) ι L S z)
    (hf : ∀ d i, Full A B (T.input d i))
    (hL : ∀ e ∈ L, (finProdFinEquiv.symm e).1 ∈ A)
    {i j : J} (hne : i ≠ j)
    (hdata : ∀ a, (finProdFinEquiv.symm (ι a)).2 ∈ B) : False := by
  classical
  let d : J → Bool := fun a => decide (a = j)
  have h := rectangular hu (hf d i) (T.reads (fun _ => true) i)
    (show directedHamiltonian m (T.input d j) = true by rw [T.reads];simp [d])
    (fun e he => T.data _ _ _ _ (fun a ha => he (ha ▸ hdata a)))
    (fun e he => T.address _ _ _ _ (fun h => he (hL _ h)))
  rw [T.reads] at h
  simp [d,hne] at h

end QGCT.Quantum.CompleteCrossing
