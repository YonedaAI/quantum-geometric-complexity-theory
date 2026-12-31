module

public import QGCT.Catalog.HardBlocks
public import QGCT.Catalog.SparseTail
public import QGCT.Catalog.AuxiliaryDistance
import Mathlib.Tactic.Linarith

/-!
# A matching obstruction from two-function requests

Compare a price exact on every singleton with one granting any single
function for free along with the inputs. Each hard-easy pair across a
common budget forces a discrepancy, already on the two-element pool.
For N functions this gives at least N^(2−o(1)) differing pools.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Sparse

variable {n : ℕ} {p q : Price m}

def ExactSingles (p : Price m) :=
  ∀ f, p.value {f} = complexity interpretation (single f)

def FreeSingles (q : Price m) :=
  ∀ f, q.value (insert f (inputs m)) = 0

def pairs (p q : Price m) :=
  {S : Pool m | S.ncard = 2 ∧ q.value S < p.value S}

theorem pairs_le (p q : Price m) :
    Fintype.card (pairs p q) ≤ Fintype.card (differing p q) := by
  have he : pairs p q ⊆ differing p q := fun _ h => h.2.ne'
  exact Fintype.card_le_of_injective (Set.inclusion he) (Set.inclusion_injective he)

/-- With one free input, ordinary complexity of the other function
alone suffices for the joint request. -/
theorem FreeSingles.pair (h : FreeSingles q) (f g : BooleanFunction m) :
    q.value {f,g} ≤ complexity interpretation (single g) := by
  let Y := insert f (inputs m)
  have hu := (Auxiliary.over q Y (Set.subset_insert _ _)).circuit_bound g
  change q.value ({g} ∪ Y) - q.value Y ≤ _ at hu
  have hz : q.value Y = 0 := h f
  rw [hz,Nat.sub_zero] at hu
  apply le_trans _ hu
  apply q.mono
  refine Set.insert_subset (Or.inr (Set.mem_insert _ _)) ?_
  exact Set.subset_union_left

theorem split_ne (f : Hard m r) (g : Easy m r) : f.val ≠ g.val := by
  intro h
  exact f.property (h.symm ▸ g.property)

theorem split_pair (hp : ExactSingles p) (hq : FreeSingles q) (f : Hard m r) (g : Easy m r) :
    ({f.val,g.val} : Pool m) ∈ pairs p q := by
  refine ⟨Set.ncard_pair (split_ne f g),?_⟩
  have he : q.value {f.val,g.val} ≤ r := (hq.pair f.val g.val).trans g.property
  have hh : r < p.value {f.val} := (hp _).symm ▸ not_le.mp f.property
  exact he.trans_lt (hh.trans_le (p.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))

theorem pairs_lower (hp : ExactSingles p) (hq : FreeSingles q) (r : ℕ) :
    Fintype.card (Hard m r) * Fintype.card (Easy m r) ≤ Fintype.card (pairs p q) := by
  let F (a : Hard m r × Easy m r) : pairs p q :=
    ⟨{a.1.val,a.2.val},split_pair hp hq _ _⟩
  have hf : Function.Injective F := by
    intro a b he
    have hs : ({a.1.val,a.2.val} : Pool m) = {b.1.val,b.2.val} := congrArg Subtype.val he
    have hh : a.1.val ∈ ({b.1.val,b.2.val} : Pool m) := hs ▸ Set.mem_insert _ _
    have hl : a.2.val ∈ ({b.1.val,b.2.val} : Pool m) := hs ▸ Set.mem_insert_of_mem _ rfl
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact (Set.mem_insert_iff.mp hh).resolve_right (split_ne _ _)
    exact (Set.mem_insert_iff.mp hl).resolve_left (split_ne _ _).symm
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective F hf

theorem exponents (t n : ℕ) (ht : 0 < t) (hk : 2*t ≤ 2^k) :
    2^(k+n) * (2*t-1) ≤ (2^(k+n)-1+(2^k-1)*2^n)*t := by
  have hn : 1 ≤ 2^n := Nat.pow_pos (by decide)
  have he : 1 ≤ 2^k := Nat.pow_pos (by decide)
  have hA : 1 ≤ 2^(k+n) := Nat.pow_pos (by decide)
  have hx : t*(1+2^n) ≤ 2^(k+n) := by
    rw [Nat.pow_add]
    calc
      _ ≤ t*(2*2^n) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*t*2^n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hk
  have hy : (2^k-1)*2^n+2^n = 2^(k+n) := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel he,Nat.pow_add]
  have h₁ : 2*t-1+1 = 2*t := by omega
  have h₂ : 2^(k+n)-1+1 = 2^(k+n) := by omega
  nlinarith only [hx,hy,h₁,h₂,congrArg (fun z => z*t) hy,
    congrArg (fun z => z*(2^(k+n))) h₁,congrArg (fun z => z*t) h₂]

/-- For every positive t, at least N^(2−1/t) pools are eventually
needed to change from exact to free singletons. -/
theorem many_pairs (t : ℕ) (ht : 0 < t) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ p q : Price m, ExactSingles p → FreeSingles q →
      (2^(2^m))^(2*t-1) ≤ Fintype.card (pairs p q)^t := by
  let k := t+1
  have hk : 2*t ≤ 2^k := by
    rw [show k = t+1 by rfl,Nat.pow_succ]
    have := Nat.lt_two_pow_self (n := t)
    omega
  obtain ⟨M,hM⟩ := bands (show 0 < k by omega)
  refine ⟨k+M,fun m hm => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ m by omega)
  intro p q hp hq
  obtain ⟨hh,hl⟩ := hM n (by omega)
  apply le_trans _ (Nat.pow_le_pow_left ((Nat.mul_le_mul hh hl).trans
    (pairs_lower hp hq _)) t)
  rw [← Nat.pow_add,← Nat.pow_mul,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (exponents t n ht hk)

end Sparse

end QGCT.Catalog
