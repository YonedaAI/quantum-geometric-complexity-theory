module

public import QGCT.Consistency.Surrounded

/-!
# A polynomial test using the final literal of each clause

A key is an assignment making the last literal of every clause
true. This condition can be tested on the unit clauses formed by
those literals. It is stable under removing either of the first
two literals of any ternary clause.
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


def tip (C : Clause ℕ) := C.reverse.take 1

def listKey (φ : Formula) := φ.map tip

def Key (τ : ℕ → Bool) (φ : Formula) := ∀ C ∈ φ, Clause.eval τ (tip C) = true

theorem Key.cons (hs : Key τ s) (hc : Clause.eval τ (tip C) = true) : Key τ (C::s) := by
  intro B hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact hc
  exact hs _ hb

theorem Key.head (h : Key τ (C::s)) : Clause.eval τ (tip C) = true := h _ List.mem_cons_self

theorem Key.tail (h : Key τ (C::s)) : Key τ s := fun _ hc => h _ (List.mem_cons_of_mem _ hc)

theorem Key.eval (h : Key τ φ) : CNF.eval τ φ = true := by
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro C hc
  obtain ⟨a,ha,ht⟩ := List.any_eq_true.mp (h _ hc)
  exact List.any_eq_true.mpr ⟨a,List.mem_reverse.mp (List.mem_of_mem_take ha),ht⟩

theorem Key.sat (h : Key τ φ) : encCNF φ ∈ Prefix.sat.language := by
  rw [semantics,decode]
  exact ⟨τ,h.eval⟩

theorem Key.replace (h : Key τ (s ++ C::t)) (he : tip B = tip C) : Key τ (s ++ B::t) := by
  intro D hd
  rcases List.mem_append.mp hd with hs|hd
  · exact h _ (List.mem_append_left _ hs)
  rcases List.mem_cons.mp hd with rfl|ht
  · rw [he]
    exact h _ (by simp)
  exact h _ (by simp [ht])

theorem listKey_poly : ComputableInPolyTime listKey encCNF encCNF := by fun_prop [listKey,tip]

theorem listKey_iff (φ : Formula) : listKey φ ∈ TwoSAT ↔ ∃ τ, Key τ φ := by
  have ht : ∀ C ∈ listKey φ, C.length ≤ 2 := by
    intro C hc
    obtain ⟨B,_,rfl⟩ := List.mem_map.mp hc
    rw [tip,List.length_take]
    omega
  change ((∀ C ∈ listKey φ, C.length ≤ 2) ∧ (∃ τ, CNF.eval τ (listKey φ) = true)) ↔ _
  rw [and_iff_right ht]
  exact exists_congr fun τ => by simp [CNF.eval_eq_true_iff,listKey,Key]

def lastLanguage : Set Word := {x | listKey (formula x) ∈ TwoSAT}

theorem lastLanguage_poly : lastLanguage ∈ P encBits := by
  have hf : ComputableInPolyTime formula encBits encCNF := by unfold formula; fun_prop
  have hr : PolyTimeReducible encBits encCNF lastLanguage TwoSAT :=
    ⟨_,listKey_poly.comp hf,fun _ => Iff.rfl⟩
  exact hr.mem_P (NL_subset_P TwoSAT.mem_NL)

def alternative : Set Word := baseline ∪ lastLanguage

theorem alternative_poly : alternative ∈ P encBits := by
  obtain ⟨f,hf,he⟩ := baseline_poly
  obtain ⟨g,hg,he'⟩ := lastLanguage_poly
  refine ⟨_,hf.bool_or' hg,?_⟩
  intro x
  simp [alternative,he,he']

theorem alternative_bracket : Bracket alternative := by
  refine ⟨Set.subset_union_left,?_⟩
  intro x hx
  rcases hx with h|h
  · exact sound x h
  obtain ⟨τ,ht⟩ := (listKey_iff _).mp h
  exact (semantics _).mpr ⟨τ,ht.eval⟩

theorem Key.in_alternative (h : Key τ φ) : encCNF φ ∈ alternative := by
  right
  change listKey (formula (encCNF φ)) ∈ TwoSAT
  rw [decode,listKey_iff]
  exact ⟨_,h⟩

end QGCT.Consistency.Faces
