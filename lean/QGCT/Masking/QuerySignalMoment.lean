module

public import QGCT.Masking.QuerySignal

/-!
# Cost transfer from coarse moments after quotient certification

The coarse channel only needs the quotient precision inequality. It
may fail the ambient precision test by an exponential factor.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

theorem after_moment (ha : 0 < α) (hl : α ≤ 1) (hb : 0 < b)
    (he : rate α (c+1) ≤ b^2) (hs : Mixed.Sees W b M) (hc : Certifies α C) :
    Transfer α (Joint.orders W (c+1)) (pair C M) := by
  obtain ⟨p,hp,ht⟩ := precision ha hb he
  apply derive (fun n => momentTest (c+1) (error b n)) (c := c) hl
    (fun _ => moment_rule ..) hp
  · intro r
    filter_upwards [hs,hc r] with n hn hh
    intro t _ hw f g hg h
    refine ⟨t,le_rfl,?_,hh f g hg h.1⟩
    change Near f g (c+1) (2*t) (error b n)
    rw [near_iff]
    have hu : error b n * (2^n)^(c+1) = 2*(2^(c+1)/b)^n := by
      rw [error,div_pow,Dense.swapped (2:ℝ) n (c+1),one_div,mul_assoc,inv_mul_eq_div]
    rw [hu]
    exact hn _ _ h.2 _ _ hw
  filter_upwards [ht] with n hn
  intro u hu k hk f g t h ht
  exact (Near.protected h ht hn.1 hn.2.1 hn.2.2).bounds (by omega) hk

theorem after_seen (ha : 0 < α) (hl : α ≤ 1) (hb : 0 < b)
    (hs : Mixed.Sees W b M) (hc : Certifies α C) :
    Transfer α (Mixed.admitted W (adjust α b)) (pair C M) := by
  apply Transfer.power
  intro c hp he
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact after_moment ha hl hb ((admitted_iff ha hb.le).mp he) hs hc

theorem stable_of_tolerates (ha : 0 < α) (hl : α ≤ 1) (hb : 1 ≤ b)
    (h : Mixed.Tolerates W b M) : Stable α W b M := by
  have hv := pow_le_pow_left₀ (zero_le_one.trans hb) (adjust_le ha hl hb) 2
  intro a he
  filter_upwards [h a he] with n hn
  intro f g hs hh
  apply hn f g _ hh
  rintro d ⟨c,hc,hp,hu⟩
  exact hs d ⟨c,hc,hp,hu.trans hv⟩

theorem conditional (ha : 0 < α) (hl : α ≤ 1) (hb : 1 ≤ b)
    (h : Mixed.Compatible W b M) :
    Conditional α (Mixed.admitted W (adjust α b)) M := by
  refine ⟨fun _ hc => after_seen ha hl (zero_lt_one.trans_le hb) h.sees hc,
    Fusion.lower ha hl hb (stable_of_tolerates ha hl hb h.tolerates) ?_⟩
  obtain ⟨D,hD,hd⟩ := h.capped
  have hv := pow_le_pow_left₀ (zero_le_one.trans hb) (adjust_le ha hl hb) 2
  exact ⟨D,hD,hd.mono fun _ hn d c hc hp hh => hn d c hc hp (hv.trans_lt hh)⟩

theorem Conditional.entries (ha : 0 < α) (hl : α ≤ 1) (hb : 1 ≤ b)
    (hw : Mixed.high_capped W (adjust α b)) :
    Conditional α (Mixed.admitted W (adjust α b)) (Mixed.Reads W b) := by
  refine ⟨fun _ hc => after_seen ha hl (zero_lt_one.trans_le hb) (reads_sees ..) hc,
    Fusion.lower ha hl hb ?_ hw⟩
  intro a he
  have hp := zero_lt_one.trans_le hb
  exact Eventually.of_forall fun _ _ _ _ h d c hc xs => (h d c hc xs).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le he.le _))

theorem Conditional.transcripts (ha : 0 < α) (hl : α ≤ 1) (hb : 1 ≤ b)
    (hw : Mixed.PrefixSmall W b) (ht : Mixed.Probes W b M) :
    Conditional α (Mixed.admitted (Mixed.down W) (adjust α b)) M :=
  conditional ha hl hb (ht.compatible (zero_lt_one.trans_le hb) hw)

theorem Conditional.physical (ha : 0 < α) (hl : α ≤ 1) (hb : 1 ≤ b)
    (hw : Mixed.PrefixSmall W b) (hL : 2 ≤ L) (hz : 1 ≤ z) :
    Conditional α (Mixed.admitted (Mixed.doubled W) (adjust α b))
      (Mixed.coherent W (Mixed.physical L z) b) :=
  conditional ha hl hb (Mixed.physical_tests (zero_lt_one.trans_le hb) hw hL hz)

end Coherent.Quotients.Fusion

end QGCT.Masking
