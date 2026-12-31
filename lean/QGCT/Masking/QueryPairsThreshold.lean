module

public import QGCT.Masking.QueryPairsMargin

/-!
# Two sharp transitions of a two-cycle Gram matrix

The matrix first loses rank at ambient width n. Its first ability
to distinguish any table from circuits of size s comes much later,
at leading order s log₂(s) / (n − log₂(s)). The upper estimate
actually certifies all but an exponentially small fraction.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Pairs

open Witness PlaceGram Leading

variable {K P n p r s q : ℕ} {F : Finset (BooleanFunction n)} {x : BooleanFunction n}

theorem Gains.mono (h : Gains F q x) {t : ℕ} (ht : q ≤ t) : Gains F t x := by
  obtain ⟨a,b,hp⟩ := gains_iff.mp h
  exact gains_iff.mpr ⟨a,b,hp.mono ht⟩

theorem Gains.hard (h : Gains (Table.circuits n s) q x) : s < size x :=
  lt_of_not_ge fun hh => h.out ((Table.in_circuits _).mpr hh)

theorem exists_gain {c : ℕ} (hc : 0 < c)
    (h : 2^c * #(failures F q) ≤ Fintype.card (BooleanFunction n)) :
    ∃ x, Gains F q x := by
  by_contra! hh
  have he : failures F q = univ := eq_univ_of_forall fun x => mem_filter.mpr ⟨mem_univ _,hh x⟩
  rw [he,card_univ] at h
  exact (lt_mul_of_one_lt_left (Fintype.card_pos) (one_lt_pow₀ (by decide) hc.ne')).not_ge h

def threshold (F : Finset (BooleanFunction n)) := sInf {q | ∃ x, Gains F q x}

theorem threshold_spec (h : ∃ x, Gains F q x) :
    threshold F ≤ q ∧ ∃ x, Gains F (threshold F) x :=
  ⟨Nat.sInf_le (s := {q | ∃ x, Gains F q x}) h,
    Nat.sInf_mem (s := {q | ∃ x, Gains F q x}) ⟨q,h⟩⟩

theorem quota_width (hP : 0 < P) (hp : 2 ≤ p) (hr : 0 < r) (hs : (p+r)^2 ≤ s) :
    p+r ≤ quota P p s r := by
  apply (quota_iff hr).mpr
  calc
    _ ≤ (2*P)*((p+r)*(p+r)) := Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
    _ = P*(2*(p+r)^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hs)

structure Transition (P n s : ℕ) : Prop where
  before : n ≤ quota P (Nat.log 2 s) s (n-Nat.log 2 s)
  first : firstLoss (Table.circuits n s) = n
  defect : ∀ q, (Witness.gram (power n 2 q) (Table.circuits n s)).rank <
    #(masks n q) ↔ n ≤ q
  saturated : ∀ q, q ≤ quota P (Nat.log 2 s) s (n-Nat.log 2 s) →
    (Witness.gram (power n 2 q) (Table.circuits n s)).rank =
      (Witness.gram (power n 2 q) univ).rank
  minimum : ∃ x, Gains (Table.circuits n s) (threshold (Table.circuits n s)) x
  bounds : quota P (Nat.log 2 s) s (n-Nat.log 2 s) < threshold (Table.circuits n s) ∧
    threshold (Table.circuits n s) ≤ limit P (Nat.log 2 s) s (n-Nat.log 2 s)
  gain : s ≤ saving P (Nat.log 2 s) s
  density : ∀ q, limit P (Nat.log 2 s) s (n-Nat.log 2 s) ≤ q →
    2^saving P (Nat.log 2 s) s * #(failures (Table.circuits n s) q) ≤ Fintype.card (BooleanFunction n)

theorem transition (hP : 0 < P) (h : Interior K p r s) (hk : 64*P ≤ K)
    (hs : (p+r)^2 ≤ s) (hp : Nat.log 2 s = p) (hr : p+r-Nat.log 2 s = r)
    (hl : Sparse (p+r) s (quota P p s r)) : Transition P (p+r) s := by
  have hn := h.band.pos.trans_le (Nat.le_add_right p r)
  have hv := hk.trans h.kp
  have hu := quota_width hP (by omega : 2 ≤ p) h.band.rpos hs
  have hc (q) (hq : q ≤ quota P p s r) : Covers (Table.circuits (p+r) s) q :=
    fun S hS => (Table.in_circuits _).mpr (hl S (hS.trans hq))
  have hc' := hc (p+r-1) (by omega)
  have hg := saving_lower (s := s) hP (by omega : 4*P ≤ p)
  obtain ⟨hq,x,hx⟩ := threshold_spec (exists_gain
    (lt_of_lt_of_le (by have := h.size;omega : 0 < s) hg) (rare hP h hk le_rfl))
  refine ⟨?_,first_exact hn hc',defect_iff hn hc',?_,⟨x,hx⟩,?_,?_,?_⟩
  · rwa [hr,hp]
  · rw [hr,hp]
    exact fun q hh => (hc q hh).saturated
  · rw [hr,hp]
    exact ⟨lt_of_not_ge fun hh => (hc _ hh).no_gains _ hx,hq⟩
  · rwa [hp]
  rw [hr,hp]
  exact fun _ hh => rare hP h hk hh

theorem power_range (hP : 0 < P) :
    ∃ j : ℕ, 0 < j ∧ ∀ n, 32 ≤ n → ∀ s, n^j ≤ s → s*n^j ≤ 2^n → Transition P n s := by
  obtain ⟨K,hK,hl⟩ := ((eventually_ge_atTop (64*P)).and (Interior.lower_cutoffs hP)).exists
  refine ⟨2*K,by omega,?_⟩
  intro n hn s hs hu
  have hw := (Nat.pow_le_pow_right (by omega : 0 < n) (by omega : 2 ≤ 2*K)).trans hs
  obtain ⟨p,r,rfl,hp,hr,h⟩ := interior_of_power hn (by omega : 0 < K) hs hu
  exact transition hP h hK hw hp hr (hl _ _ _ h).2

end Coherent.Pairs

end QGCT.Masking
