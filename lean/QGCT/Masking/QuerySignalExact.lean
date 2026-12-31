module

public import QGCT.Masking.QuerySignalPhysical

/-!
# Exact threshold for a bounded accurate window combined with adaptive and coherent tests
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

open Mixed (once)

variable {P : Prop} {L z : ℝ}


theorem HiddenRange.paired (h : HiddenRange α r b) (hα : 0<α) (hl : α≤1)
    (ha : 2≤a) (hb : 1≤b) (he : b<2) (hL : 2≤L) (hz : 1≤z)
    (hA : Base A) (hf : BelowFull A) (hc : 0<c) (hj : 0<j) (hd : Short D)
    (k : ℕ) (P : Prop) :
    DepthClassification α A r
      (pair (Mixed.Reads (window (fun _ => k) c P) a) (paired_tests D j b L z))
      ((P ∧ 2^(r+1)≤k) ∧ rate α j ≤ b^2 ∧ Coverage A D) := by
  have hp := zero_lt_one.trans_le hb
  apply (h.activation hα hl ha hp hA hf (Conditional.paired hα hl hb hj hL hz hd)
    (EditTolerance.paired hp he hL hz hd j) hc k P).iff
  rw [powered_coverage hA hf]

theorem HiddenRange.paired_gap (h : HiddenRange α r b) (hα : 0<α) (hl : α≤1)
    (ha : 2≤a) (hb : 1≤b) (he : b<2) (hL : 2≤L) (hz : 1≤z)
    (hc : 0<c) (hj : 0<j) (hd : Short D)
    (hx : ¬ ((P ∧ 2^(r+1)≤k) ∧ rate α j ≤ b^2)) :
    Everywhere α r (pair (Mixed.Reads (window (fun _ => k) c P) a) (paired_tests D j b L z)) := by
  have hp := zero_lt_one.trans_le hb
  by_cases ht : P ∧ 2^(r+1)≤k
  · have hu := (Conditional.paired hα hl hb hj hL hz hd).lower
    have hm : Magnitude.interval (fun n => 2*D n) (fun _ => rate α j ≤ b^2) =
        fun _ => ∅ := by
      ext
      simp [Magnitude.interval,show ¬ rate α j ≤ b^2 from fun hh => hx ⟨ht,hh⟩]
    rw [hm] at hu
    let W := window (fun _ => k) c P
    have hh : Mixed.high_capped W (adjust α a) :=
      ⟨fun _ => k,by fun_prop,Eventually.of_forall fun _ _ _ hu _ _ => hu.1⟩
    have hw := (Profile.entries hα hl ha hh).lower.combine hu
    have hv (U : ℕ → Set ℕ) : Joint.union U (fun _ => ∅) = U := by
      ext; simp [Joint.union]
    rw [hv] at hw
    obtain ⟨B,hB,p,hp',hh⟩ := hw.shallow_gaps hα hl r k
    exact ⟨B,hB,p,hp',hh.mono fun n hn => hn (bound_window a α c k P n)⟩
  exact h.blind (by linarith) hp (EditTolerance.paired hp he hL hz hd j) hc ht

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s u : CosetSection H) {T : ℕ → ℕ}

theorem place_paired (P : Place K) (hr : HiddenRange α r b) (hα : 0<α) (hl : α≤1)
    (ha : 2≤a) (hb : 1≤b) (he : b<2) (hL : 2≤L) (hz : 1≤z)
    (hA : Base A) (hf : BelowFull A) (hj : 0<j) (hd : Short D) (k : ℕ) :
    let C := Cycles.measured h s u P (fun _ => k) a
    let T := paired_tests D j b L z
    let ok := Odd (degree P / Nat.gcd H.index (degree P)) ∧ 2^(r+1) ≤ k
    DepthClassification α A r (pair C T) (ok ∧ rate α j ≤ b^2 ∧ Coverage A D) ∧
       (¬ (ok ∧ rate α j ≤ b^2) → Everywhere α r (pair C T)) := by
  rw [Cycles.measured_eq _ _ _ _ _ (by linarith : 0<a),window_read]
  have hc := Nat.gcd_pos_of_pos_right H.index (degree_pos P)
  exact ⟨hr.paired hα hl ha hb he hL hz hA hf hc hj hd k _,
    hr.paired_gap hα hl ha hb he hL hz hc hj hd⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
