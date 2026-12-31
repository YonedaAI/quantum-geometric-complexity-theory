module

public import QGCT.Quantum.SurplusSafe
public import QGCT.Quantum.ShieldDominator

/-!
# Counting short inputs of pair dominators

An input is short up to a gate if it can reach each earlier affected
gate in at most d steps. Among all gates that dominate such a label
and a second label, take the earliest. Its ordinary support misses
at most 8m arcs. All other short labels must already be among its
at most 2^d nearby inputs.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Cone QGCT.Quantum.Cone.Dominator QGCT.Quantum.Surplus

namespace QGCT.Quantum.Brief

open QGCT.BooleanSemantics

variable {n m d : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {g h k : Fin C.size} {w : Wire n C.size} {i j : Fin n}

def nearby (C : Circuit signature n 1) : ℕ → Wire n C.size → Finset (Fin n)
  | _, .input i => {i}
  | 0, .gate _ => ∅
  | d+1, .gate g => (args C g).biUnion (nearby C d)

lemma nearby_card (C : Circuit signature n 1) (d) (w : Wire n C.size) :
    (nearby C d w).card ≤ 2^d := by
  induction d generalizing w with
  | zero => cases w <;> simp [nearby]
  | succ d ih =>
    cases w with
    | input i => simp only [nearby,card_singleton]; exact Nat.one_le_pow _ _ (by decide)
    | gate g =>
      rw [nearby,pow_succ']
      refine card_biUnion_le.trans ((sum_le_sum fun w _ => ih w).trans ?_)
      simpa using Nat.mul_le_mul_right (2^d) (card_args C g)

def Close (C : Circuit signature n 1) (i : Fin n) (g : Fin C.size) (d : ℕ) :=
  ∀ h ≤ g, i ∈ inputs C (.gate h) → i ∈ nearby C d (.gate h)

def Fused (C : Circuit signature n 1) (E : Finset (Fin n)) (d : ℕ) (i : Fin n) :=
  ∃ g, Close C i g d ∧ Dominates C (.gate g) i ∧
    ∃ j ∈ E, i ≠ j ∧ Dominates C (.gate g) j

open Classical in
def fused (C : Circuit signature n 1) (E : Finset (Fin n)) (d : ℕ) :=
  E.filter (Fused C E d)

@[simp] lemma mem_fused : i ∈ fused C E d ↔ i ∈ E ∧ Fused C E d i := by
  classical
  exact mem_filter

theorem fused_count {G : Circuit signature (m*m) 1} {B : Finset (Fin (m*m))}
    {f : BooleanFunction (m*m)} {k : ℕ} (hp : Shield.Panels f B k)
    (hc : G.Computes interpretation (single f)) (d : ℕ) :
    (fused G B d).card ≤ 8*m + 2^d := by
  classical
  by_cases h : (fused G B d).Nonempty
  · choose g hcl hi hj using fun i : ↥(fused G B d) => (mem_fused.mp i.property).2
    obtain ⟨i,_,ht⟩ := exists_min_image (univ : Finset ↥(fused G B d)) g
      ⟨⟨_,h.choose_spec⟩,mem_univ _⟩
    obtain ⟨j,hj',hne,hd⟩ := hj i
    have hl := global_support hp hc (mem_fused.mp i.property).1 hj' hne (hi i) hd
    have hs : fused G B d ⊆ (B \ inputs G (.gate (g i))) ∪ nearby G d (.gate (g i)) := by
      intro t hm
      by_cases ho : t ∈ inputs G (.gate (g i))
      · exact mem_union_right _ (hcl ⟨t,hm⟩ _ (ht _ (mem_univ _)) ho)
      exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_fused.mp hm).1,ho⟩)
    exact (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add hl (nearby_card _ _ _)))
  simp [not_nonempty_iff_eq_empty.mp h]

theorem hamiltonian_fused {G : Circuit signature (m*m) 1} (hm : 30 ≤ m)
    (hc : G.Computes interpretation (single (directedHamiltonian m))) (d : ℕ) :
    (fused G (arcInputs m) d).card ≤ 8*m+2^d := by
  have hp := Shield.restricted (m:=m) (k:=0) ∅ (fun _ => false)
    (by simpa [Scope.vertices] using hm)
  have he : Shield.problem (m:=m) ∅ (fun _ => false) = directedHamiltonian m := by
    funext x
    rw [Shield.problem,show mix ∅ (fun _ => false) x = x by funext; simp [mix]]
  rw [he] at hp
  simpa [Shield.free] using fused_count hp hc d

end QGCT.Quantum.Brief
