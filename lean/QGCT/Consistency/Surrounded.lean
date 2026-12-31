module

public import QGCT.Consistency.Boxes

/-!
# A simultaneous obstruction around one parent

All proper members of a three-way deletion family have the same
answer, opposite to the parent's answer, and a common evaluation
under one assignment. Each ternary clause of this one parent
forces the original executable test, using its own adjacent cuts.
The simultaneous condition is equivalent to the uniform goal.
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


variable {i : ℕ} {S : Finset Formula}

def report (i : ℕ) (φ : Formula) := pIndexed (i,encCNF φ)

structure Surrounded (i n : ℕ) (φ : Formula) (S : Finset Formula) : Prop where
  mixed : Mixed n φ
  ternary : 0 < degree φ
  amount : S.card = 3^degree φ
  center : φ ∈ S
  shorter : ∀ ψ ∈ S, Trim ψ φ
  opposite : ∀ ψ ∈ S, ψ ≠ φ → report i ψ = !(report i φ)
  fails : ∀ s t u v w, φ = s ++ [u,v,w]::t →
    let x := encCNF φ
    let y := encCNF (s ++ [v,w]::t)
    let z := encCNF (s ++ [u,w]::t)
    Width.Adjacent (delta n) x y z ∧ Deletion.Split x y z ∧
      conflict x y z (pIndexed (i,x)) (pIndexed (i,y)) (pIndexed (i,z)) = true

theorem FirstError.absent (H : FirstError (Uniform.Search.base i) n φ)
    (he : report i φ = true) : encCNF φ ∉ Prefix.sat.language :=
  fun h => H.wrong ⟨fun _ => h,fun _ => he⟩

theorem FirstError.present (H : FirstError (Uniform.Search.base i) n φ)
    (he : report i φ = false) : encCNF φ ∈ Prefix.sat.language := by
  by_contra hh
  exact H.wrong ⟨fun h => False.elim (Bool.false_ne_true (he.symm.trans h)),fun h => False.elim (hh h)⟩

theorem FirstError.evaluator (H : FirstError (Uniform.Search.base i) n φ) :
    ∃ τ, CNF.eval τ φ = !(report i φ) := by
  cases he : report i φ with
  | true =>
    refine ⟨fun _ => false,Bool.eq_false_iff.mpr (fun h => H.absent he ?_)⟩
    rw [semantics,decode]
    exact ⟨_,h⟩
  | false =>
    have h := H.present he
    rw [semantics,decode] at h
    exact h

theorem FirstError.opposite (H : FirstError (Uniform.Search.base i) n φ)
    (he : Trim ψ φ) (hne : ψ ≠ φ) (ht : CNF.eval τ ψ = !(report i φ)) :
    report i ψ = !(report i φ) := by
  have hh := H.correct he hne
  cases hd : report i φ with
  | true =>
    apply Bool.eq_false_iff.mpr
    intro hp
    have hs := hh.mp hp
    rw [semantics,decode] at hs
    obtain ⟨σ,hσ⟩ := hs
    apply H.absent hd
    rw [semantics,decode]
    exact ⟨σ,he.reflect hσ⟩
  | false =>
    apply hh.mpr
    rw [semantics,decode]
    exact ⟨τ,ht.trans (by rw [hd]; rfl)⟩

theorem FirstError.surrounded (H : FirstError (Uniform.Search.base i) n φ)
    (hc : Width.Calibrated (Uniform.Search.base i)) :
    ∃ S τ, Surrounded i n φ S ∧ ∀ ψ ∈ S, CNF.eval τ ψ = !(report i φ) := by
  obtain ⟨τ,hτ⟩ := H.evaluator
  obtain ⟨S,hs,hφ,hh⟩ := box H.mixed τ
  have he (ψ) (hψ : ψ ∈ S) := (hh _ hψ).2.trans hτ
  refine ⟨S,τ,⟨H.mixed,H.positive hc,hs,hφ,fun _ hψ => (hh _ hψ).1,
    fun _ hψ hn => H.opposite (hh _ hψ).1 hn (he _ hψ),?_⟩,he⟩
  rintro s t u v w rfl
  exact ⟨H.mixed.adjacent,canonical s t u v [w],H.indexed⟩

theorem Surrounded.wrong (H : Surrounded i n φ S) :
    Uniform.Search.base i ≠ Prefix.sat.language := by
  obtain ⟨s,t,u,v,w,he⟩ := H.mixed.has_three H.ternary
  have hf := (conflict_iff (fun x => pIndexed (i,x)) _ _ _).mp (H.fails _ _ _ _ _ he).2.2
  change Fails (Uniform.Search.base i) _ _ _ at hf
  intro h
  rw [h] at hf
  exact detects.mp hf.detect (correct _)

theorem calibrated_iff : YonedaAI.UniformGoal ↔
    ∀ i, Width.Calibrated (Uniform.Search.base i) → ∀ k, ∃ n > k, ∃ φ S, Surrounded i n φ S := by
  constructor
  · intro hg i hi k
    obtain ⟨n,hn,φ,h⟩ := first_error hg (Uniform.Search.base_poly i) k
    obtain ⟨S,_,hh,_⟩ := h.surrounded hi
    exact ⟨n,hn,φ,S,hh⟩
  intro h
  rw [uniform_sat]
  intro hp
  obtain ⟨i,he⟩ := Uniform.Search.exhaustive hp
  have hc : Width.Calibrated (Uniform.Search.base i) := by rw [he]; exact fun _ _ => Iff.rfl
  obtain ⟨_,_,_,_,hh⟩ := h i hc 0
  exact hh.wrong he

theorem bracket_iff : YonedaAI.UniformGoal ↔
    ∀ i, Bracket (Uniform.Search.base i) → ∀ k, ∃ n > k, ∃ φ S τ,
      Surrounded i n φ S ∧ report i φ = false ∧ ∀ ψ ∈ S, CNF.eval τ ψ = true := by
  constructor
  · intro hg i hi k
    obtain ⟨n,hn,φ,h⟩ := first_error hg (Uniform.Search.base_poly i) k
    obtain ⟨S,τ,hh,he⟩ := h.surrounded hi.calibrated
    have hx : report i φ = false := Bool.eq_false_iff.mpr (fun hy => h.absent hy (hi.2 _ hy))
    exact ⟨n,hn,φ,S,τ,hh,hx,fun _ hz => (he _ hz).trans (by rw [hx]; rfl)⟩
  intro h
  rw [uniform_sat]
  intro hp
  obtain ⟨i,he⟩ := Uniform.Search.exhaustive hp
  obtain ⟨_,_,_,_,_,hh,_⟩ := h i (he.symm ▸ Benchmark.upper) 0
  exact hh.wrong he

end QGCT.Consistency.Faces
