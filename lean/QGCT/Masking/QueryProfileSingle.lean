module

public import QGCT.Masking.QueryProfileBits

/-!
# Exact tradeoffs for a single powered observation process

At every base that does not already cover the full truth table up to
powers, both a precision constraint and the order-times-bits condition
are necessary and sufficient. All comparisons include equality.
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

theorem single (ha : 0 < α) (hl : α ≤ 1) (hb : 0 < b)
    (hw : Free.Window W) (hc : Covered W b M)
    (hp : 2 ≤ b → Profile α (Magnitude.interval D (fun _ => P)) M)
    (hA : Base A) (he : BelowFull A) (r : ℕ) :
    Classification α A r M (2 ≤ b ∧ P ∧ Coverage A D) := by
  rcases lt_or_ge b 2 with h|h
  · exact (hc.classify hl hw hb h hA r).iff (iff_of_false he (fun hh => h.not_ge hh.1))
  apply ((hp h).classify ha hl hA r).iff
  rw [and_iff_right h]
  by_cases hu : P
  · simpa only [hu,true_and] using interval_coverage (D := D) hA
  have hv : Magnitude.interval D (fun _ => P) = fun _ => ∅ := by
    ext n t
    simp [Magnitude.interval,hu]
  rw [hv,load_empty]
  exact iff_of_false he (fun hh => hu hh.1)

theorem support_tradeoff (ha : 0 < α) (hl : α ≤ 1) (hq : Sparsify.Geometric Q a) (ha' : 1 ≤ a)
    (hb : 0 < b) (hc : 0 < c) (hd : Short D) (hA : Base A) (he : BelowFull A) (r : ℕ) :
    Classification α A r (Joint.sparse (once D c) Q b)
      (2 ≤ b ∧ rate α c ≤ a*b^2 ∧ Coverage A D) := by
  rw [← Coverage.double]
  apply single ha hl hb (once_window hd.poly c) (half_sparse hb) _ hA he r
  intro hp
  have hu := Profile.supported ha hl hq ha' hp (hd.small _ c)
  rw [Mixed.admitted_doubled hc,admitted_iff ha (by positivity),mul_pow,
    Real.sq_sqrt (by positivity)] at hu
  exact hu

theorem transcript_tradeoff (ha : 0 < α) (hl : α ≤ 1) (hb : 0 < b) (hc : 0 < c)
    (ht : Mixed.Probes (once D c) b M) (hd : Short D) (hA : Base A) (he : BelowFull A) (r : ℕ) :
    Classification α A r M (2 ≤ b ∧ rate α c ≤ b^2 ∧ Coverage A D) := by
  apply single ha hl hb (once_window hd.poly c) (half_transcripts hb ht) _ hA he r
  intro hp
  have hu := Profile.transcripts ha hl hp (hd.small _ c) ht
  rw [Mixed.admitted_once hc,admitted_iff ha hb.le] at hu
  exact hu

theorem bounded_tradeoff (ha : 0 < α) (hl : α ≤ 1) (hb : 0 < b) (hc : 0 < c)
    (hL : 2 ≤ L) (hz : 1 ≤ z) (hd : Short D) (hA : Base A) (he : BelowFull A) (r : ℕ) :
    Classification α A r (Mixed.coherent (once D c) (Mixed.physical L z) b)
      (2 ≤ b ∧ rate α c ≤ b^2 ∧ Coverage A D) := by
  rw [← Coverage.double]
  apply single ha hl hb (once_window hd.poly c) (half_physical _ hb) _ hA he r
  intro hp
  have hu := Profile.physical ha hl hp (hd.small _ c) hL hz
  rw [Mixed.admitted_doubled hc,admitted_iff ha hb.le] at hu
  exact hu

theorem unrestricted_tradeoff (ha : 0 < α) (hl : α ≤ 1) (hb : 0 < b) (hc : 0 < c)
    (hd : PolynomiallyBounded D) (hA : Base A) (he : BelowFull A) (r : ℕ) :
    Classification α A r (Joint.full (once D c) b) (2 ≤ b ∧ Coverage A D) := by
  rw [← Coverage.double,← true_and (Coverage ..)]
  apply single ha hl hb (once_window hd c) (half_full hb) _ hA he r
  intro hp
  have hu : Joint.active (once D c) =
      Magnitude.interval (fun n => 2*D n) (fun _ => True) := by
    ext n d
    constructor
    · rintro ⟨_,⟨_,h,rfl,rfl⟩,_⟩
      exact ⟨h,trivial⟩
    exact fun h => ⟨c,⟨D n,h.1,rfl,rfl⟩,hc⟩
  rw [← hu]
  exact Profile.unrestricted α hp (j := c) (fun _ _ _ hu => hu.2.le)

end Coherent.Quotients.Fusion

end QGCT.Masking
