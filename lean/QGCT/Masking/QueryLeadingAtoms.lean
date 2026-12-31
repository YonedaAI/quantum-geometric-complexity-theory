module

public import QGCT.Masking.QueryLeadingCubature

/-!
# Sharp logarithmic cost of weighted moment formulas

A competing formula may use arbitrary prototype truth tables and
complex coefficients. Once there are at least 2^(s floor(log₂ s))
parity features, its logarithmic atom count is at least asymptotic
to the logarithm of the number of circuits. The unweighted formula
using all distinct small tables attains the same leading order.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Leading

open Witness

variable {K P n p r s q d t m : ℕ} {G : Finset (BooleanFunction n)}
    {w : BooleanFunction n → ℂ}

theorem RankBounds.floor (h : RankBounds (2*P+1) m d t)
    (hd : 2^m ≤ d) (hm : 2*(P+1)*n ≤ m) {z : ℕ} (ht : t ≤ z*2^n) :
    2^(P*m) ≤ z^(P+1) := by
  have hh : ∃ j, (2*P+1)*m ≤ (2*P+1+1)*j ∧ 2^j ≤ t := by
    rcases h.lower with he|hh
    · exact ⟨m,Nat.mul_le_mul_right _ (Nat.le_succ _),hd.trans_eq he.symm⟩
    exact hh
  obtain ⟨j,hj,hj'⟩ := hh
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2^n)^(P+1))
  rw [← mul_pow]
  apply le_trans _ (Nat.pow_le_pow_left (hj'.trans ht) _)
  rw [← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by linarith only [hm,hj])

theorem Interior.dimension (h : Interior K p r s) (hk : 32*P ≤ K)
    (hP : 0 < P) (hq : limit P p s r ≤ q) :
    2^(p*s) ≤ #(masks (p+r) q) := by
  let t := limit P p s r
  have hu : buffer p r ≤ r := (buffer_le p r).trans h.wr
  have ht := broad_capacity h.band.rpos hP h.upper
  have hm : 2^(r-buffer p r)*t ≤ 2^(p+r) := by
    apply (Nat.mul_le_mul_left _ ht).trans
    rw [← pow_add,show r-buffer p r+(p+buffer p r) = p+r by omega]
  have hb := (Nat.mul_le_mul_right s (Nat.le_add_right p 15)).trans (h.cost_limit hP hk)
  apply ((Nat.pow_le_pow_right (by decide) hb).trans (Table.masks_lower hm)).trans
  refine card_le_card fun U hU => mem_filter.mpr ⟨mem_univ _,?_⟩
  exact (mem_filter.mp hU).2.trans hq

structure Atoms (P n s : ℕ) : Prop where
  upper : #(Table.circuits n s)^P ≤ 2^((P+1)*(Nat.log 2 s*s))
  enough : ∀ q, limit P (Nat.log 2 s) s (n-Nat.log 2 s) ≤ q →
    2^(Nat.log 2 s*s) ≤ #(masks n q)
  lower : ∀ q, 2^(Nat.log 2 s*s) ≤ #(masks n q) → ∀ G w,
    Cubature (Recovery.distinct n (2*q)) (Table.circuits n s) G w →
      2^(P*(Nat.log 2 s*s)) ≤ #G^(P+1)

theorem atoms (hP : 0 < P) :
    ∃ j : ℕ, 0 < j ∧ ∀ n, 32 ≤ n → ∀ s, n^j ≤ s → s*n^j ≤ 2^n → Atoms P n s := by
  obtain ⟨K,hK,hl⟩ := ((eventually_ge_atTop (32*(P+1))).and
    (Interior.lower_cutoffs (by omega : 0 < 2*(2*P+1)+1))).exists
  refine ⟨2*K,by omega,?_⟩
  intro n hn s hs hu
  obtain ⟨p,r,rfl,hp,hr,h⟩ := interior_of_power hn (by omega) hs hu
  have hv : p+r ≤ s := by have := h.size; omega
  have hk := hK.trans h.kp
  constructor
  · rw [hp]
    have hh : Table.circuits (p+r) s ⊆ cloud (Table.circuits (p+r) s) := fun _ hf => own_cloud hf
    have he : p+r+1 ≤ s := by have := h.size; omega
    apply (Nat.pow_le_pow_left ((card_le_card hh).trans (count he h.lower h.upper)) _).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by linarith only [Nat.mul_le_mul_right s (show 14*P ≤ p by omega)])
  · rw [hr,hp]
    exact fun _ hq => h.dimension (by omega) hP hq
  rw [hp]
  intro q hd G w hw
  have hb := h.profile (by omega : 14*(2*P+1+1) ≤ K) (hl _ _ _ h).2 q
  exact hb.floor hd (Nat.mul_le_mul (by omega) hv) hw.card

end Coherent.Leading

end QGCT.Masking
