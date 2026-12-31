module

public import QGCT.Consistency.Proper

/-!
# The first erroneous number of ternary clauses

Among aligned formulas with binary and ternary clauses minimize
the number of ternary clauses at which a candidate is wrong.
Every strict erasure is then correct. Every remaining ternary
clause, at any position, forces an executable failure against
the same parent.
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


structure FirstError (F : Set Word) (n : ℕ) (φ : Formula) : Prop where
  mixed : Mixed n φ
  wrong : ¬Right F (encCNF φ)
  smaller : ∀ ψ, Mixed n ψ → degree ψ < degree φ → Right F (encCNF ψ)

theorem minimal (h : Mixed n φ) (he : ¬Right F (encCNF φ)) :
    ∃ ψ, FirstError F n ψ := by
  have hex : ∃ d, ∃ ψ, Mixed n ψ ∧ ¬Right F (encCNF ψ) ∧ degree ψ = d :=
    ⟨_,φ,h,he,rfl⟩
  obtain ⟨ψ,hψ,hw,hd⟩ := Nat.find_spec hex
  refine ⟨ψ,hψ,hw,?_⟩
  intro ρ hr hl
  by_contra hh
  exact hl.not_ge (hd.trans_le (Nat.find_min' hex ⟨ρ,hr,hh,rfl⟩))

theorem first_error (hg : YonedaAI.UniformGoal) (hf : F ∈ P encBits) (k : ℕ) :
    ∃ n > k, ∃ φ, FirstError F n φ := by
  obtain ⟨φ,hφ,he⟩ := Width.lower hg hf k
  exact ⟨_,by unfold Width.magnify; omega,minimal
    (Mixed.of_three (Width.raised_regular k hφ)) he⟩

theorem FirstError.positive (H : FirstError F n φ) (hc : Width.Calibrated F) :
    0 < degree φ :=
  Nat.pos_of_ne_zero (fun h => H.wrong (hc _ (H.mixed.binary h)))

theorem FirstError.correct (H : FirstError F n φ) (he : Trim ψ φ) (hn : ψ ≠ φ) :
    Right F (encCNF ψ) :=
  H.smaller _ (he.properties H.mixed).1 (he.shorter H.mixed hn)

theorem FirstError.erase (H : FirstError F n (s ++ [u,v,w]::t))
    (he : B.Sublist [u,v,w]) (hl : B.length = 2) :
    Right F (encCNF (s ++ B::t)) := by
  apply H.correct (H.mixed.erase he hl.ge)
  intro hh
  have hm := (List.cons.inj (List.append_cancel_left hh)).1
  simp [hm] at hl

theorem FirstError.fails (H : FirstError F n (s ++ [u,v,w]::t)) :
    Fails F (encCNF (s ++ [u,v,w]::t)) (encCNF (s ++ [v,w]::t)) (encCNF (s ++ [u,w]::t)) := by
  have hs := canonical s t u v [w]
  have hy := H.erase ((List.Sublist.refl _).cons u) rfl
  have hz := H.erase (((List.Sublist.refl _).cons v).cons_cons u) rfl
  exact Or.inr ⟨hs,fun h => H.wrong ((h.trans (or_congr hy hz)).trans hs.correct.symm)⟩

theorem FirstError.indexed {i : ℕ} (H : FirstError (Uniform.Search.base i) n (s ++ [u,v,w]::t)) :
    let x := encCNF (s ++ [u,v,w]::t)
    let y := encCNF (s ++ [v,w]::t)
    let z := encCNF (s ++ [u,w]::t)
    conflict x y z (pIndexed (i,x)) (pIndexed (i,y)) (pIndexed (i,z)) = true :=
  (conflict_iff (fun x => pIndexed (i,x)) _ _ _).mpr H.fails

theorem Mixed.adjacent (H : Mixed n (s ++ [u,v,w]::t)) :
    Width.Adjacent (delta n) (encCNF (s ++ [u,v,w]::t))
      (encCNF (s ++ [v,w]::t)) (encCNF (s ++ [u,w]::t)) := by
  obtain ⟨_,_,hn,ha⟩ := H _ (List.mem_append_right _ (List.mem_cons_self (a := [u,v,w])))
  have hu := ha u List.mem_cons_self
  have hv := ha v (by simp)
  have hne : u ≠ v := fun h => by simp [h] at hn
  have hh := distinct s t [w] hne
  refine ⟨encCNF s,Width.unitWord u,Width.unitWord v,delimit (code [w]) ++ encCNF t,
    by rw [Width.unitWord_length,hu],by rw [Width.unitWord_length,hv],?_,?_,?_,?_⟩
  · intro he
    exact hh (by simp only [Catalog.Split.concat,clause_cons,Width.cons_delimit,he])
  all_goals simp only [Catalog.Split.concat,clause_cons,Width.cons_delimit,List.append_assoc]

end QGCT.Consistency.Faces
