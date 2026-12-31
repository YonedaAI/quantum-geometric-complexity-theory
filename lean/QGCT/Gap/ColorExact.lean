module

public import QGCT.Gap.ColorAssembly

/-!
# Exact realization of graph multicoloring by one Boolean output

For every nonempty graph with a disjointness representation,
saving d gates against the baseline 3N on N copies is equivalent
to an N-color d-fold coloring. A reserve returned unchanged does
not affect the conclusion.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V I : Type} {G : V → V → Prop} [Fintype V] [Fintype I]

namespace Model

variable (M : Model G I) {u v : V} {x y : BitString (arity V I)}

theorem first_small (v : V) : M.small (M.path v).a :=
  ⟨v,(M.path v).ab.trans (M.path v).bc⟩

theorem last_large (v : V) : ¬ M.small (M.path v).d := by
  rintro ⟨w,hw⟩
  have ht := hw (idx (some (.inr (.inr (.inr v)))))
  simp [path,atom,Bool.le_iff_imp] at ht

theorem last_large' (v : V) : ¬ M.small (mirror (M.path v).d) := by
  intro hh
  have ht := M.small_control hh
  simp [control,path,mirror,atom] at ht

theorem alternates (v : V) :
    M.target (M.path v).a = true ∧ M.target (M.path v).b = false ∧
    M.target (M.path v).c = true ∧ M.target (M.path v).d = false := by
  have hz : M.event Set.univ (M.path v).a = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    simp only [event,decide_eq_true_eq] at hh
    obtain ⟨w,_,hw⟩ := hh
    have ht := hw (idx (some (.inr (.inl w))))
    simp [path,atom,Bool.le_iff_imp] at ht
  have hb : M.event Set.univ (M.path v).b = true := by
    simp only [event,decide_eq_true_eq]
    exact ⟨v,Set.mem_univ _,le_rfl⟩
  have h₁ : M.small (M.path v).b := ⟨v,(M.path v).bc⟩
  have h₂ : M.small (M.path v).c := ⟨v,le_rfl⟩
  have h₃ : rest (M.path v).b = false := by simp [rest,path,atom]
  have h₄ : rest (M.path v).c = true := by
    apply decide_eq_true
    exact ⟨v,by simp [path,atom]⟩
  rw [M.target_low (M.first_small v),M.target_low h₁,M.target_low h₂,
    M.target_mid (M.last_large v) (M.last_large' v),hz,hb,h₃,h₄]
  simp [control,path,atom]

theorem full [Nonempty V] : M.diagram.Full {M.target} := by
  constructor
  · obtain ⟨v⟩ := ‹Nonempty V›
    intro hh
    obtain ⟨ha,hb,_⟩ := M.alternates v
    have hu := hh.2 _ (Set.mem_singleton _) (M.path v).ab
    exact Bool.false_ne_true (hb.symm.trans (Bool.le_iff_imp.mp hu ha))
  intro v
  obtain ⟨ha,hb,hc,hd⟩ := M.alternates v
  have h₁ : ¬ precedes {M.target} (M.path v).a (M.path v).b :=
    fun h => Bool.false_ne_true (hb.symm.trans (h _ (Set.mem_singleton _) ha))
  have h₂ : ¬ precedes {M.target} (M.path v).c (M.path v).d :=
    fun h => Bool.false_ne_true (hd.symm.trans (h _ (Set.mem_singleton _) hc))
  simp only [diagram,Fan.charge,Fan.Path.rows,drops_cons,h₁,h₂,ite_false,drops_one]
  omega

variable [Nonempty V] {d N : ℕ}

theorem exact_cost : invariantCost 2 {M.target} N + d ≤ 3*N ↔ Coloring G N d :=
  equivalence _ M.assembly M.full

theorem reserve {Z : Multiset (Pool (arity V I))} {c : ℕ}
    (h : Run (invariantRules (arity V I) 2) (Z+N • {∅}) (Z+N • {{M.target}}) c) :
    invariantCost 2 {M.target} N ≤ c := by
  by_cases he : c ≤ 3*N
  · have hh := M.diagram.lower M.full h (show c+(3*N-c) ≤ 3*N by omega)
    have := M.exact_cost.mpr hh
    omega
  have h₀ : Coloring G N 0 := by
    refine ⟨N • {∅},by simp,?_,fun _ => Nat.zero_le _⟩
    intro A hA
    have : A = ∅ := by
      by_contra hn
      simp [hn] at hA
    rw [this]
    simp [Stable]
  have := M.exact_cost.mpr h₀
  omega

end Model

end QGCT.Gap.Slices.Colors
