module

public import QGCT.Masking.QueryFusionUnion

/-!
# A composition rule for structural preservation and its converse

The lower property uses one pair on the common quotient cube with
an adjustable, fixed exponential allowance at discarded orders.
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

theorem Lower.combine (h : Lower α U M) (k : Lower α V N) :
    Lower α (union U V) (pair M N) := by
  obtain ⟨a,ha,D,hD,hu⟩ := h
  obtain ⟨b,hb,E,hE,hv⟩ := k
  refine ⟨min a b,lt_min ha hb,fun n => D n + E n,by fun_prop,?_⟩
  filter_upwards [hu,hv] with n hn hm
  intro P f g hs hh
  have hp := zero_le_one.trans (lt_min ha hb).le
  exact ⟨hn P f g (fun d hd => hs d (.inl hd)) (Joint.band_mono hh (Nat.le_add_right ..)
    (pow_le_pow_left₀ hp (min_le_left _ _) _)),
    hm P f g (fun d hd => hs d (.inr hd)) (Joint.band_mono hh (Nat.le_add_left ..)
    (pow_le_pow_left₀ hp (min_le_right _ _) _))⟩

theorem Criterion.combine (h : Criterion α U M) (k : Criterion α V N) :
    Criterion α (union U V) (pair M N) :=
  ⟨(h.upper.weaken (N := pair M N) (U := U) (fun _ => Set.Subset.rfl)
    (fun _ _ _ hh => hh.1)).combine
      (k.upper.weaken (fun _ => Set.Subset.rfl) (fun _ _ _ hh => hh.2)),h.lower.combine k.lower⟩

theorem low (h : ∀ c, 0 < c → c ≤ j → Upper α (Joint.orders W c) M) :
    Upper α (Joint.limited (Joint.orders W) j) M := by
  induction j with
  | zero =>
    intro r K hK f g he
    have hh : ∀ᶠ n in atTop, f n = g n := by
      filter_upwards [he] with n hn
      exact hn.resolve_right fun hh => by obtain ⟨c,hc,hl,_⟩ := hh.2.1; omega
    have hf : Joint.Transfers (fun _ => ∅) (fun _ _ _ => True) := Joint.vacuous.upper
    exact hf K hK f g (hh.mono fun _ hg => Or.inl hg)
  | succ j ih =>
    have hu := ih (fun c hp hl => h c hp (Nat.le_succ_of_le hl))
    apply (hu.combine (h (j+1) (by omega) le_rfl)).weaken _ (fun _ _ _ hh => hh)
    rintro n d ⟨c,hc,hl,he⟩
    rcases Nat.eq_or_lt_of_le hl with rfl|hm
    · exact Or.inr he
    exact Or.inl ⟨c,hc,by omega,he⟩

theorem power (h : ∀ c, 0 < c → 2^(c+1) ≤ b^2 → Upper α (Joint.orders W c) M) :
    Upper α (Mixed.admitted W b) M := by
  obtain ⟨j,_,he⟩ := Mixed.cutoff b
  apply (low (W := W) (j := j) (fun c hp hl => h c hp ((he c hp).mp hl))).weaken _
    (fun _ _ _ hh => hh)
  rintro n d ⟨c,hc,hp,hl⟩
  exact ⟨c,hp,(he c hp).mpr hl,hc⟩

theorem Upper.sufficient (h : Upper α U M) (hu : Enough U) (r : ℕ) : Both (width α) id r M := by
  obtain ⟨K,hK,hk⟩ := Magnitude.enough_iff.mp hu
  have hh (f g : Tables) (he : ∀ᶠ n in atTop, Tree (width α n) r (g n) ∧ M n (f n) (g n)) :
      Noise.Comparable f g :=
    h r K hK f g ((he.and hk).mono fun _ hn => Or.inr ⟨hn.1.1,hn.2,hn.1.2⟩)
  exact ⟨fun f g he => (hh f g he).1,fun f g he => (hh f g he).2⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
