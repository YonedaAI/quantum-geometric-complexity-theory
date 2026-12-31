module

public import QGCT.Quantum.SatTraceAdaptive

/-!
# A degree versus distinct shared gate tradeoff on the fixed SAT tables
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

variable {S T U : Block n k} {s t : Signs n k} {x y : BitString n}
    {X : Finset (BitString n)} {I : Type}

variable {K : Type} [Field K] {C : DAG p}

theorem monomial_count (A : Type) [Fintype A] (m : ℕ) :
    (small A m).card ≤ 2^(((Fintype.card A).size+2)*m) := by
  by_cases hz : m = 0
  · rw [hz,small_zero,Nat.mul_zero,pow_zero]
  let L := (Fintype.card A).size
  have he : Fintype.card A ≤ 2^L*m :=
    (Nat.lt_size_self _).le.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz))
  rw [pow_mul]
  refine (small_card _ (Nat.one_le_pow _ _ (by decide)) he).trans ?_
  exact Nat.pow_le_pow_left (by rw [pow_add];unfold L;omega) _

theorem degree_price (h : Overlap p) (hd : 3*d ≤ n) (hn : 2 ≤ n)
    (hc : Solves p C) (hl : LowDegree K C m) :
    d ≤ ((width p+C.size).size+2) * m := by
  have hs := (degree_size h hd hn hc hl).trans (monomial_count _ _)
  rw [wire_card] at hs
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hs

theorem degree_refined (h : Overlap p) (hd : 3*d ≤ n) (hn : 2 ≤ n)
    (hc : Solves p C) (hl : LowDegree K C m) (hm : 0 < m) :
    2^d ≤ (3*((width p + C.size) / m + 1))^m := by
  have he : Fintype.card (Wire (width p) C.size) ≤ ((width p + C.size)/m+1)*m := by
    rw [wire_card,Nat.add_mul,Nat.one_mul,Nat.mul_comm _ m]
    have hh := Nat.mod_add_div (width p + C.size) m
    have ht := Nat.mod_lt (width p + C.size) hm
    omega
  exact (degree_size h hd hn hc hl).trans (small_card _ (Nat.succ_pos _) he)

variable {L s c b : ℕ}

lemma poly_size (hl : 1 ≤ L) (hs : s ≤ L^c) : (L+s).size ≤ (c+1)*L.size+1 := by
  have he : L ≤ L^(c+1) := by
    simpa using Nat.pow_le_pow_right hl (show 1 ≤ c+1 by omega)
  have ht : s ≤ L^(c+1) := hs.trans (Nat.pow_le_pow_right hl (by omega))
  have hu : L^(c+1) < 2^((c+1)*L.size) := by
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_size_self L) (by omega)
  apply Nat.size_le.mpr
  rw [pow_succ]
  omega

variable {q : Program signature (288*m) k} {D : DAG q}

theorem Good.power (hq : Good m q) (hm : 0 < m) (hc : Solves q D)
    (hl : LowDegree K D b) (hb : ((c+1)*(width q).size+3)*b < 96*m) :
    (width q)^c < D.size := by
  by_contra! hs
  have hp := degree_price hq.2 (d:=96*m) (by omega) (by omega) hc hl
  have ht := poly_size (by have := hq.length.1;omega) hs
  have hu : (width q+D.size).size+2 ≤ (c+1)*(width q).size+3 := by omega
  exact hb.not_ge (hp.trans (Nat.mul_le_mul_right b hu))

/-- A uniform degree allowance of order L/(log² L log log L). -/
def degreeAllowance (L : ℕ) := allowance L / (L.size * L.size.size)

lemma Good.degree_le (hq : Good m q) (hm : 0 < m) (ht : 2^(2^c) ≤ width q) :
    ((c+1)*(width q).size+3)*degreeAllowance (width q) < 96*m := by
  let L := width q
  have hl : 2^c < L.size := Nat.lt_size.mpr ht
  have hh : c < L.size.size := Nat.lt_size.mpr hl.le
  have he : 0 < L.size := Nat.size_pos.mpr (by have := hq.length.1;unfold L;omega)
  have hj : (c+1)*L.size+3 ≤ 4*(L.size * L.size.size) := by
    have hp : c+1 ≤ L.size.size := hh
    have hi := Nat.mul_le_mul_right L.size hp
    nlinarith
  have hu := Nat.mul_le_mul_right (degreeAllowance L) hj
  rw [Nat.mul_assoc 4] at hu
  have hs : (L.size*L.size.size)*degreeAllowance L ≤ m :=
    (Nat.mul_div_le _ _).trans (hq.allowance_le hm)
  exact lt_of_le_of_lt hu (by omega)

/-- Restricted divergence in the original shared Circuit type. The field
is arbitrary and may differ from length to length. -/
theorem degree_divergence (c t : ℕ) :
    ∃ L ≥ t, ∀ (K : Type) [Field K] (D : Circuit signature L 1),
      D.Computes interpretation (single (Prefix.sat.language.slice L)) →
        LowDegree K D (degreeAllowance L) → L^c < D.size := by
  obtain ⟨m,k,q,hm,hq,ht,_⟩ := cofinal 0 (max t (2^(2^c)))
  refine ⟨width q,(le_max_left _ _).trans ht,?_⟩
  intro K _ D hD hl
  exact hq.power hm hD hl (hq.degree_le hm ((le_max_right _ _).trans ht))

theorem wire_divergence (c t : ℕ) :
    ∃ L ≥ t, ∀ D : Circuit signature L 1,
      D.Computes interpretation (single (Prefix.sat.language.slice L)) →
        FewWires D (degreeAllowance L) → L^c < D.size := by
  obtain ⟨L,ht,h⟩ := degree_divergence c t
  exact ⟨L,ht,fun D hD he => h ℚ D hD (he.low ℚ)⟩

end QGCT.Quantum.SatTrace
