module

public import QGCT.Quantum.SatBlockBounds

/-!
# Matching cost exponents on every parity projection
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatBlock

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L k m d g p b s : ℕ} {e : BitString n → BitString L}
    {f h : BooleanFunction n} {η : ℕ → ℕ}
    {S T : Set (BooleanFunction n)} {A B : Finset (Fin n)} {R : List (BooleanFunction n)}
    {P : Program signature L m} {w : Wire L m}

variable {r c N H : ℕ} {a : Fin n → Fin L}

theorem total_dyadic (ha : ∀ x, e x ∘ a = x) (hr : Dyadic r) (hn : r ≤ n) :
    ∃ C : Circuit signature L 1, response C e = parity n ∧ C.size ≤ 24*r*n ∧
      r * SatBand.totalCost C e ∅ ^ 2 ≤ 256*n^3 := by
  obtain ⟨b,hb,hs,hu,_⟩ := cover (k:=2) hr.pos hn (by norm_num)
  obtain ⟨C,hC,hg,hp⟩ := direct_bound ha (hr.pos.trans_le hn) hr hb hs hu
  refine ⟨C,hC,hg,(Nat.mul_le_mul_left r (Nat.pow_le_pow_left hp 2)).trans ?_⟩
  linarith only [Nat.mul_le_mul_left (n^2) hu]

theorem cost_dyadic (ha : ∀ x, e x ∘ a = x) (hr : Dyadic r) (hn : r ≤ n) (hN : r ≤ N) :
    ∃ C : Circuit signature L 1, response C e = parity n ∧ C.size ≤ 24*r*n ∧
      r * SatBand.clippedCost C e N ∅ ^ 3 ≤ 4096*n^3*N := by
  obtain ⟨b,hb,hs,hu,hm⟩ := cover (k:=2) hr.pos hn (by norm_num)
  obtain ⟨c,hc,ht,hv,_⟩ := cover (k:=3) hr.pos hN (by norm_num)
  have hh : ∃ C : Circuit signature L 1, response C e = parity n ∧ C.size ≤ 24*r*n ∧
      SatBand.clippedCost C e N ∅ ≤ 8*n*c := by
    by_cases h : b ≤ c
    · obtain ⟨C,hC,hg,hp⟩ := direct_bound ha (hr.pos.trans_le hn) hr hb hs hu
      exact ⟨C,hC,hg,(clipped_le C e N).trans (hp.trans (Nat.mul_le_mul_left (8*n) h))⟩
    have he : r*c^2 ≤ n := (not_le.mp (fun hx => h (hm c hc hx))).le
    exact grouped_bound ha (hr.pos.trans_le hn) hr hc he ht
  obtain ⟨C,hC,hg,hp⟩ := hh
  refine ⟨C,hC,hg,(Nat.mul_le_mul_left r (Nat.pow_le_pow_left hp 3)).trans ?_⟩
  linarith only [Nat.mul_le_mul_left (n^3) hv]

lemma approximate (hr : 0 < r) : ∃ b, Dyadic b ∧ b ≤ r ∧ r ≤ 2*b := by
  refine ⟨2^(Nat.log 2 r),⟨_,rfl⟩,Nat.pow_log_le_self 2 hr.ne',?_⟩
  have hh := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r
  rw [pow_succ'] at hh
  exact hh.le


end QGCT.Quantum.SatBlock
