module

public import QGCT.Cycles.SatCloudReset

/-!
# Raw suffixes force arbitrary partial assignments

Any prefix preserving the positive suffixes of one length admits
all assignments to names whose unit clauses fit in a suffix after
the fixed synchronization and padding costs.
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

def Preserve (P : Word) (m : ℕ) :=
  ∀ x : Word, x.length = m → x ∈ sat.language → P ++ x ∈ sat.language

def lock (τ : ℕ → Bool) (l : List ℕ) : CNF ℕ := l.map fun v => [(v,τ v)]

def cost (l : List ℕ) := 8*(l.map Nat.size).sum + 11*l.length

theorem lock_length (τ : ℕ → Bool) (l : List ℕ) :
    (encCNF (lock τ l)).length = cost l := by
  induction l with
  | nil => simp [lock,encCNF,cost]
  | cons v l ih =>
    have he : lock τ (v::l) = atom v (τ v) ++ lock τ l := rfl
    rw [he,concat,List.length_append,atom_length,ih,Encoding.encNat_apply,Nat.size_eq_bits_len]
    simp only [cost,List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem lock_eval (σ τ : ℕ → Bool) (l : List ℕ) :
    CNF.eval σ (lock τ l) = true ↔ ∀ v ∈ l, σ v = τ v := by
  induction l with
  | nil => simp [lock]
  | cons v l ih =>
    have he : lock τ (v::l) = atom v (τ v) ++ lock τ l := rfl
    rw [he,CNF.eval_append,Bool.and_eq_true,eval_atom,ih]
    simp

theorem Preserve.extend {P : Word} (h : Preserve P m) (τ : ℕ → Bool)
    (l : List ℕ) (hl : cost l + 23 ≤ m) :
    ∃ σ : ℕ → Bool, CNF.eval σ (formula (P ++ reset)) = true ∧ ∀ v ∈ l, σ v = τ v := by
  let y := encCNF (lock τ l) ++ tailWord (m - (cost l + 23))
  have hy : y ∈ sat.language := by
    refine (semantics _).mpr ⟨τ,?_⟩
    rw [show y = _ from rfl,read_prefix,CNF.eval_append,Bool.and_eq_true,lock_eval]
    exact ⟨fun _ _ => rfl,tail_eval _ _⟩
  have hx : (reset ++ y).length = m := by
    simp only [y,List.length_append,reset_length,lock_length,tail_length]
    omega
  have he := h (reset ++ y) hx ((after_reset y).mpr hy)
  rw [← List.append_assoc,semantics,reset_decode] at he
  obtain ⟨σ,hσ⟩ := he
  unfold y at hσ
  rw [read_prefix,CNF.eval_append,Bool.and_eq_true,CNF.eval_append,Bool.and_eq_true,
    lock_eval] at hσ
  exact ⟨σ,hσ.1,hσ.2.1⟩

def varsOf (C : Clause ℕ) := (C.map Prod.fst).dedup

def heavy (m : ℕ) (C : Clause ℕ) := m < cost (varsOf C) + 23

def core (m : ℕ) (φ : CNF ℕ) : CNF ℕ := φ.filter fun C => decide (heavy m C)

theorem Preserve.short {P : Word} (h : Preserve P m) (τ : ℕ → Bool)
    {C : Clause ℕ} (hC : C ∈ formula (P ++ reset)) (hs : ¬ heavy m C) :
    Clause.eval τ C = true := by
  obtain ⟨σ,hσ,he⟩ := h.extend τ (varsOf C) (le_of_not_gt hs)
  obtain ⟨l,hl,ht⟩ := List.any_eq_true.mp (List.all_eq_true.mp hσ C hC)
  apply List.any_eq_true.mpr
  refine ⟨l,hl,?_⟩
  have hv := he l.1 (by rw [varsOf,List.mem_dedup]; exact List.mem_map_of_mem hl)
  simpa only [Literal.eval,hv] using ht

theorem Preserve.reduce {P : Word} (h : Preserve P m) (τ : ℕ → Bool) :
    CNF.eval τ (formula (P ++ reset)) = true ↔
      CNF.eval τ (core m (formula (P ++ reset))) = true := by
  constructor
  · intro he
    exact List.all_eq_true.mpr fun C hC => List.all_eq_true.mp he C (List.mem_filter.mp hC).1
  intro he
  refine List.all_eq_true.mpr fun C hC => ?_
  by_cases hs : heavy m C
  · exact List.all_eq_true.mp he C (List.mem_filter.mpr ⟨hC,decide_eq_true hs⟩)
  exact h.short τ hC hs

end Suffix

end CloudGeometry

end QGCT.Cycles
