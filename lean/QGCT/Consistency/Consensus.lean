module

public import QGCT.Consistency.KeyBox

/-!
# An exact local criterion with both children accepted

A sound polynomial language is required to contain the polynomial
benchmark. On exact ternary formulas either a cyclic rotation
changes its answer, or a single rejected keyed parent has both
children accepted at every ternary clause. The latter case
simultaneously forces acceptance of all nonidentity selections
among three shortening choices per ternary clause.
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

structure Consensus (i n : ℕ) (φ : Formula) (S : Finset Formula) : Prop
    extends Surrounded i n φ S where
  no : report i φ = false
  known : listKey φ ∈ TwoSAT
  same : ∀ ψ ∈ S, listKey ψ = listKey φ
  all : ∀ ψ, Trim ψ φ → ψ ≠ φ → listKey ψ = listKey φ → report i ψ = true
  both : ∀ s t u v w, φ = s ++ [u,v,w]::t →
    report i (s ++ [v,w]::t) = true ∧ report i (s ++ [u,w]::t) = true

theorem Consensus.witness (H : Consensus i n φ S) :
    ∃ τ, ∀ ψ ∈ S, Key τ ψ ∧ CNF.eval τ ψ = true := by
  obtain ⟨τ,hτ⟩ := (listKey_iff φ).mp H.known
  exact ⟨τ,fun ψ hψ => ⟨hτ.eq (H.same _ hψ),(hτ.eq (H.same _ hψ)).eval⟩⟩

theorem Missing.consensus (H : Missing (Uniform.Search.base i) n φ τ)
    (hc : Width.Calibrated (Uniform.Search.base i)) : ∃ S, Consensus i n φ S := by
  have hn : report i φ = false := Bool.eq_false_iff.mpr H.omitted
  obtain ⟨S,hs,hφ,hh⟩ := key_box H.mixed
  refine ⟨S,⟨⟨H.mixed,H.positive hc,hs,hφ,fun _ hψ => (hh _ hψ).1,?_,?_⟩,hn,
    (listKey_iff _).mpr ⟨_,H.key⟩,fun _ hψ => (hh _ hψ).2,H.accept,?_⟩⟩
  · intro ψ hψ hne
    rw [hn]
    exact H.accept _ (hh _ hψ).1 hne (hh _ hψ).2
  · rintro s t u v w rfl
    refine ⟨H.mixed.adjacent,canonical _ _ _ _ _,?_⟩
    apply (conflict_iff (fun x => pIndexed (i,x)) _ _ _).mpr
    exact Or.inr ⟨canonical _ _ _ _ _,fun he => H.omitted (he.mpr (Or.inl H.pair.1))⟩
  rintro s t u v w rfl
  exact H.pair

def Exchange (i n : ℕ) :=
  ∃ (s t : Formula) (u v w : Term), Width.Regular n 3 (s ++ [u,v,w]::t) ∧
    report i (s ++ [u,v,w]::t) ≠ report i (s ++ [v,w,u]::t)

theorem exchange_iff (i n : ℕ) : Exchange i n ↔ ¬ Stable (Uniform.Search.base i) n := by
  constructor
  · rintro ⟨s,t,u,v,w,hr,hn⟩ hs
    exact hn (Bool.eq_iff_iff.mpr (hs s t u v w hr))
  intro hn
  by_contra hh
  apply hn
  intro s t u v w hr
  exact Bool.eq_iff_iff.mp (of_not_not (fun he => hh ⟨s,t,u,v,w,hr,he⟩) :
    report i (s ++ [u,v,w]::t) = report i (s ++ [v,w,u]::t))

theorem either (hg : YonedaAI.UniformGoal) (hi : Bracket (Uniform.Search.base i)) (k : ℕ) :
    ∃ n > k, Exchange i n ∨ ∃ φ S, Consensus i n φ S := by
  obtain ⟨φ,hφ,he⟩ := Width.lower hg (Uniform.Search.base_poly i) k
  let n := Width.magnify k φ+1
  refine ⟨n,by unfold n Width.magnify; omega,?_⟩
  by_cases h : Stable (Uniform.Search.base i) n
  · obtain ⟨ψ,τ,hw,hn,hk⟩ := h.miss (Width.raised_regular k hφ) hi he
    obtain ⟨ρ,hh⟩ := key_minimal (Mixed.of_three hw) hn hk
    exact Or.inr ⟨ρ,hh.consensus hi.calibrated⟩
  exact Or.inl ((exchange_iff _ _).mpr h)

theorem stable_iff : YonedaAI.UniformGoal ↔
    ∀ i, Bracket (Uniform.Search.base i) → (∀ n, Stable (Uniform.Search.base i) n) →
      ∀ k, ∃ n > k, ∃ φ S, Consensus i n φ S := by
  constructor
  · intro hg i hi hs k
    obtain ⟨n,hn,h⟩ := either hg hi k
    exact ⟨n,hn,h.resolve_left (fun he => (exchange_iff _ _).mp he (hs _))⟩
  intro h
  rw [uniform_sat]
  intro hp
  obtain ⟨i,he⟩ := Uniform.Search.exhaustive hp
  obtain ⟨_,_,_,_,hc⟩ := h i (he.symm ▸ Benchmark.upper)
    (by rw [he]; exact sat_stable) 0
  exact hc.wrong he

theorem either_iff : YonedaAI.UniformGoal ↔
    ∀ i, Bracket (Uniform.Search.base i) → ∀ k,
      ∃ n > k, Exchange i n ∨ ∃ φ S, Consensus i n φ S := by
  refine ⟨fun hg _ hi => either hg hi,?_⟩
  intro h
  apply stable_iff.mpr
  intro i hi hs k
  obtain ⟨n,hn,h⟩ := h i hi k
  exact ⟨n,hn,h.resolve_left (fun he => (exchange_iff _ _).mp he (hs _))⟩

theorem cofinal_no_consensus (j : ℕ) :
    ∃ i ≥ j, Bracket (Uniform.Search.base i) ∧ ∀ n φ S, ¬Consensus i n φ S := by
  obtain ⟨i,hi,he⟩ := exists_setOf_pIndexed_eq alternative_poly j
  have he : Uniform.Search.base i = alternative := he
  refine ⟨i,hi,he.symm ▸ alternative_bracket,?_⟩
  intro n φ S hc
  obtain ⟨τ,hτ⟩ := (listKey_iff _).mp hc.known
  have hh : encCNF φ ∈ Uniform.Search.base i := by rw [he]; exact hτ.in_alternative
  exact Bool.false_ne_true (hc.no.symm.trans hh)

end QGCT.Consistency.Faces
