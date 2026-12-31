module

public import QGCT.Gap.ZoneBuffer

/-!
# Uniform confinement with bounded width and bounded state count

One family of at most 2^O(n + s² log(n+s)) pools works for all
targets up to price t, with s = (k+1)(t+1). Every pool contains
strictly fewer than 2(s+1) non-input wires. At most a fixed number
of auxiliary empty pools are used, independently of the batch size.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Zone

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {D : Set (Pool n)} {p q : Pool n → ℚ} {r a : ℚ}

def stateBits (n k t : ℕ) := exponent n (threshold k t)

theorem stateBits_poly {K T : ℕ → ℕ} (hk : PolynomiallyBounded K) (ht : PolynomiallyBounded T) :
    PolynomiallyBounded (fun n => stateBits n (K n) (T n)) := by
  apply exponent_poly
  unfold threshold
  fun_prop

def ratio (p : Pool n → ℚ) (T : Pool n) : ℝ := ((p T-p ∅:ℚ):ℝ)

structure Match (D : Set (Pool n)) (T : Pool n) (k : ℕ) (p q : Pool n → ℚ) : Prop where
  target : T ∈ D
  dual : Optimal (moves D) ∅ T p
  lower : maximumPrice T ≤ ratio p T
  upper : (q T:ℝ) + k*ratio p T ≤ ((k+1:ℕ):ℝ)*maximumPrice T
  batches : ∃ b C : ℕ, ∀ N : ℕ, ∃ c, Buffered D T b N c ∧
    N*ratio p T ≤ c ∧ (c:ℝ) ≤ N*ratio p T + C

theorem Match.simple (h : Match D T k p q) (hq : 0 ≤ q T) :
    (k:ℝ)*ratio p T ≤ ((k+1:ℕ):ℝ)*maximumPrice T :=
  (le_add_of_nonneg_left (by exact_mod_cast hq : (0:ℝ) ≤ q T)).trans h.upper

theorem Buffered.optimum (h : Buffered D T b N c) (hp : Feasible (moves D) p) :
    N*ratio p T ≤ c := by
  unfold ratio
  exact_mod_cast Run.reserve_bound h hp

theorem Region.optimal (h : Region D (threshold k t) q) (hk : 0 < k)
    (ht : maximumPrice T ≤ t) : ∃ p, Match D T k p q := by
  have hh : (0:ℚ) < k := by exact_mod_cast hk
  have hm : (((k:ℚ):ℝ)+1)*maximumPrice T < ((threshold k t:ℚ):ℝ) := by
    simpa only [Rat.cast_natCast,Nat.cast_succ] using margin k ht
  have he := h.target hh.le hm
  obtain ⟨p,Z,K,c,hop,hz,hk',hr,h₁,_,hc⟩ := h.certificate hh hm
  have heq : (K:ℝ)*ratio p T = c := by unfold ratio; exact_mod_cast hc
  have hl : maximumPrice T ≤ ratio p T := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk')
    rwa [heq]
  have hu : (q T:ℝ) + k*ratio p T ≤ ((k+1:ℕ):ℝ)*maximumPrice T := by
    simpa only [ratio,Rat.cast_natCast,Nat.cast_succ] using h.upper hh hm hop.feasible
  refine ⟨p,he,hop,hl,hu,?_⟩
  obtain ⟨b,C,hb⟩ := h.prepare.every h.toDown hz he hk' hr
  refine ⟨b,C,fun N => ?_⟩
  obtain ⟨d,hd,he'⟩ := hb N
  refine ⟨d,hd,hd.optimum hop.feasible,?_⟩
  have hm' : ((N/K:ℕ):ℝ)*K ≤ N := by exact_mod_cast Nat.div_mul_le_self N K
  have hc' := mul_le_mul_of_nonneg_right hm' ((global_nonneg T).trans hl)
  rw [mul_assoc,heq] at hc'
  exact (show (d:ℝ) ≤ ((N/K:ℕ):ℝ)*c + C by exact_mod_cast he').trans
    (add_le_add_left hc' _)

theorem Region.certify (h : Region D (threshold k t) q) (hp : Feasible (moves D) p)
    (T : Pool n) (x : ℝ) (hx : x ≤ t)
    (hl : ((k+1:ℕ):ℝ)*x ≤ q T + k*ratio p T) : x ≤ maximumPrice T := by
  by_cases ht : maximumPrice T ≤ t
  · have hm : (((k:ℚ):ℝ)+1)*maximumPrice T < ((threshold k t:ℚ):ℝ) := by
      simpa only [Rat.cast_natCast,Nat.cast_succ] using margin k ht
    have hq := h.compare (show (0:ℚ) ≤ k by positivity) hp T
    have he := h.target (show (0:ℚ) ≤ k by positivity) hm
    rw [mix_in he,Rat.cast_min,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast] at hq
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.succ_pos k))
    apply hl.trans
    simpa only [ratio,Rat.cast_natCast,Nat.cast_succ] using
      ((min_le_iff.mp hq).resolve_left (by simpa only [Rat.cast_natCast] using hm.not_ge))
  exact hx.trans (le_of_not_ge ht)

theorem confinement (n t : ℕ) (hk : 0 < k) :
    ∃ (D : Set (Pool n)) (q : Pool n → ℚ),
      Region D (threshold k t) q ∧ Nat.card D ≤ 2^stateBits n k t ∧
      (∀ S ∈ D, (Balance.paid S).card < 2*(threshold k t+1)) ∧
      ∀ T : Pool n, maximumPrice T ≤ t → ∃ p, Match D T k p q := by
  obtain ⟨D,q,h⟩ := region n (show 0 < threshold k t by unfold threshold; positivity)
  exact ⟨D,q,h,h.card,h.small,fun _ hp => h.optimal hk hp⟩

end QGCT.Gap.Library.Zone
