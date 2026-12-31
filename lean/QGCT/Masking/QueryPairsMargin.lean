module

public import QGCT.Masking.QueryPairsMass

/-!
# Entropy margin above the two-cycle recognition threshold

The projected derivative uses half the addresses. Removing one
address bit still leaves a positive fraction of the circuit entropy
as a surplus at any fixed relative distance above the threshold.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Pairs

open Witness PlaceGram Leading

variable {K P n p r s q : ℕ}

def saving (P p s : ℕ) := p*s/(4*P)

theorem saving_le : 4*P*saving P p s ≤ p*s :=
  Nat.mul_div_le _ _

theorem saving_lower (hP : 0 < P) (hp : 4*P ≤ p) : s ≤ saving P p s :=
  (Nat.le_div_iff_mul_le (by positivity : 0 < 4*P)).mpr
    ((mul_comm ..).trans_le (Nat.mul_le_mul_right s hp))

theorem block_surplus (hP : 0 < P) (h : Interior K p r s) (hk : 64*P ≤ K)
    (hq : q = limit P p s r) :
    saving P p s + (p+15)*s ≤ block p r*q := by
  let l := Leading.buffer p r+1
  have hl : 4*(P+1)*l ≤ r := (block_large h (by omega : 8*(P+1) ≤ K)).1
  have hu : 4*P*l ≤ r := (Nat.mul_le_mul_right _ (by omega : 4*P ≤ 4*(P+1))).trans hl
  have hr : l ≤ r := (Nat.le_mul_of_pos_left _ (by positivity)).trans hu
  have hp := hk.trans h.kp
  have hs : r ≤ s := by have := h.size; omega
  have hv : r*q ≤ 2*(p*s) := by
    apply Nat.le_of_mul_le_mul_left _ hP
    apply ((limit_iff hP h.band.rpos).mp hq.le).trans
    rw [← mul_assoc P]
    exact Nat.mul_le_mul_right _ (by omega)
  have hh : (P+1)*(p*s) < P*r*(q+1) := by
    rw [hq]
    exact Nat.lt_mul_div_succ _ (Nat.mul_pos hP h.band.rpos)
  apply Nat.le_of_mul_le_mul_left _ hP
  change _ ≤ P*((r-l)*q)
  linarith only [hh,hv,Nat.mul_le_mul_right q hu,Nat.mul_le_mul_right s hp,
    Nat.mul_le_mul_left P hs,saving_le (P := P) (p := p) (s := s),
    congrArg (fun i => P*i*q) (Nat.sub_add_cancel hr)]

theorem margin (hP : 0 < P) (h : Interior K p r s) (hk : 64*P ≤ K)
    (hq : limit P p s r ≤ q) :
    2^saving P p s * (#(Table.circuits (p+r) s) * 2^(2*(p+r))) ≤ #(masks (p+r-1) q) := by
  let t := limit P p s r
  have hm : masks (p+r-1) t ⊆ masks (p+r-1) q :=
    fun _ hh => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hh).2.trans hq⟩
  have hu : t ≤ 2^(p+Leading.buffer p r) := broad_capacity h.band.rpos hP h.upper
  have hl := (block_large h (by omega : 8*(P+1) ≤ K)).1
  have hb : Leading.buffer p r+1 ≤ r := (Nat.le_mul_of_pos_left _ (by positivity)).trans hl
  have he : 2^(block p r)*t ≤ 2^(p+r-1) := by
    apply (Nat.mul_le_mul_left _ hu).trans
    rw [← pow_add,show block p r+(p+Leading.buffer p r) = p+r-1 by unfold block; omega]
  have hd : Table.circuits (p+r) s ⊆ cloud (Table.circuits (p+r) s) := fun _ => own_cloud
  have hc := (card_le_card hd).trans
    (Leading.count (by have := h.size;omega) h.lower h.upper)
  apply le_trans _ ((Table.masks_lower he).trans (card_le_card hm))
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)).trans
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ (block_surplus hP h hk rfl)
  exact Nat.add_le_add_left (by have := h.size; nlinarith) _

theorem rare (hP : 0 < P) (h : Interior K p r s) (hk : 64*P ≤ K)
    (hq : limit P p s r ≤ q) :
    2^saving P p s * #(failures (Table.circuits (p+r) s) q) ≤
      Fintype.card (BooleanFunction (p+r)) := by
  have hn : 0 < p+r := (h.band.pos.trans_le (Nat.le_add_right ..))
  have hf := (Table.nonempty_classes (n := p+r) (s := s) (.inl hn)).1
  have hh := card_pos.mpr hf
  apply Nat.le_of_mul_le_mul_left _ (by positivity :
    0 < #(Table.circuits (p+r) s) * 2^(2*(p+r)))
  rw [← mul_assoc,mul_comm _ (2^saving P p s)]
  exact (Nat.mul_le_mul_right _ (margin hP h hk hq)).trans (failure_mass hn _ _)

end Coherent.Pairs

end QGCT.Masking
