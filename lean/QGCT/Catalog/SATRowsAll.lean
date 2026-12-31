module

public import QGCT.Catalog.SATRowBound

/-!
# One address for every error allowance and every candidate language

Counting codes bounds the union of all cheaply handled rows. A
geometric sum then leaves one negative address that works for all
smaller error allowances simultaneously.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Rows

open Paired

variable {t r u : ℕ} {i : Name d}

theorem union_count (ht : t < d) (hb : b < read d p t * (u+1))
    (hh : b < 8*(h*(h-1))) :
    (allRows d p t b).card ≤ 2^(Census.bits u+h+t) := by
  let F := univ.filter (fun A : Finset (Name d) => Useful p t b A)
  choose k q P hP hR using fun A : ↥F =>
    Useful.represent (mem_filter.mp A.property).2 ht hb
  let f (A : ↥F) := Census.stamp (hP A) (P A)
  have hi : Function.Injective f := by
    intro A B he
    exact Subtype.ext (same (hR A) (hR B) he)
  have hu : F.card ≤ 2^(Census.bits u) := by
    simpa only [Fintype.card_coe,Census.indices] using Fintype.card_le_of_injective f hi
  change (F.biUnion id).card ≤ _
  rw [Nat.add_assoc,pow_add]
  refine card_biUnion_le.trans (le_trans ?_ (Nat.mul_le_mul_right _ hu))
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro A hA
  obtain ⟨_,L,hL,rfl⟩ := (mem_filter.mp hA).2
  exact (held_card hL hh).le

theorem available_iff (p t b : ℕ) (i : Name d) : i ∈ allRows d p t b ↔
    ∃ L, Cheap L (span d p) b ∧ Handles L p t i := by
  constructor
  · intro hx
    obtain ⟨A,ha,h⟩ := mem_biUnion.mp hx
    obtain ⟨_,L,hL,rfl⟩ := (mem_filter.mp ha).2
    exact ⟨L,hL,(mem_filter.mp h).2⟩
  rintro ⟨L,hL,h⟩
  have hi : i ∈ held L d p t := mem_filter.mpr ⟨mem_univ _,h⟩
  exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,⟨_,hi⟩,L,hL,rfl⟩,hi⟩

def fee (d p t u : ℕ) := read d p t * (u+1)

def expensive (p r u : ℕ) (i : Name d) :=
  ∀ t ≤ r, ∀ L, Handles L p t i → fee d p t u ≤ price L (span d p)

def easy (d p r u : ℕ) :=
  (range (r+1)).biUnion (fun t => allRows d p t (fee d p t u-1))

theorem cost_of_absent (hi : i ∉ easy d p r u) : expensive p r u i := by
  intro t ht L hh
  by_contra! hn
  exact hi (mem_biUnion.mpr ⟨t,mem_range.mpr (Nat.lt_succ_of_le ht),
    (available_iff _ _ _ _).mpr ⟨L,price_le.mp (by omega),hh⟩⟩)

theorem geometric (a r : ℕ) :
    ∑ t ∈ range r, 2^(a+t) < 2^(a+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,← Nat.add_assoc,pow_succ]
    omega

theorem easy_count (hr : r < d) (hh : fee d p 0 u ≤ 8*(h*(h-1))) :
    (easy d p r u).card < 2^(Census.bits u+h+(r+1)) := by
  refine card_biUnion_le.trans_lt (lt_of_le_of_lt ?_ (geometric _ _))
  apply sum_le_sum
  intro t ht
  have hp : 0 < fee d p t u := Nat.mul_pos (by unfold read distance; omega) (Nat.succ_pos _)
  have hb : fee d p t u ≤ fee d p 0 u :=
    Nat.mul_le_mul_right _ (by unfold read; omega)
  have hc : fee d p t u-1 < fee d p t u := by omega
  exact union_count (by have := mem_range.mp ht; omega) hc (hc.trans_le (hb.trans hh))

theorem simultaneous (hs : Census.bits u+h+r < d) (hh : fee d p 0 u ≤ 8*(h*(h-1))) :
    ∃ i : Name d, expensive p r u i := by
  have hu := easy_count (show r < d by omega) hh
  have hc : (easy d p r u).card < (univ : Finset (Name d)).card := by
    rw [card_univ,Fintype.card_fin]
    exact hu.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  by_contra! hn
  exact hc.not_ge (card_le_card (fun i _ => by
    by_contra he
    exact hn i (cost_of_absent he)))

end Rows

end QGCT.Catalog.Split
