module

public import QGCT.Masking.QueryFusionAmbient

/-!
# One-power criteria at every positive precision base

Order and precision are independent constraints. The two channels
controlled by the support impose the same ambient condition as fully
unrestricted observations.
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


variable {c₀ : ℕ} {P : Prop} {T : ℕ → ℕ} {B L : ℝ}

open Mixed (once doubled admitted down)

def Sharp (α : ℝ) (r : ℕ) (M : Magnitude.Tests) (P : Prop) :=
  (Preserves size (width α) id r M ↔ P) ∧
    (Preserves batchSize (width α) id r M ↔ P)

theorem sharp_of_window (ha : 0 < α) (hl : α ≤ 1) (hb : 0 < b) (r : ℕ)
    (hw : Free.Window W) (hc : Covered W b M)
    (hu : 2 ≤ b → Criterion α U M) (ht : Enough U ↔ P) :
    Sharp α r M (2 ≤ b ∧ P) := by
  rcases lt_or_ge b 2 with h|h
  · have hh := hc.failure hl hw hb h r
    exact ⟨iff_of_false (fun he => hh (.inl he)) (fun he => h.not_ge he.1),
      iff_of_false (fun he => hh (.inr he)) (fun he => h.not_ge he.1)⟩
  simpa only [Sharp,h,true_and,ht] using (hu h).sharp ha hl r

def Short (D : ℕ → ℕ) := (fun n => (D n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ))

theorem Short.poly (h : Short D) : PolynomiallyBounded D := by
  apply (show PolynomiallyBounded id by fun_prop).mono
  filter_upwards [Mixed.sublinear h 1] with n hn
  simpa only [one_mul,id_eq] using hn

theorem Short.small (h : Short D) (v : ℝ) (c : ℕ) : Mixed.PrefixSmall (once D c) v :=
  Mixed.small ⟨D,Mixed.sublinear h,Eventually.of_forall fun _ _ _ hu => hu.1.le⟩

theorem interval : Enough (Magnitude.interval D (fun _ => P)) ↔ P ∧ Scale D := by
  rw [Magnitude.interval_iff,Filter.eventually_const,scale_iff_bigO]

theorem twice : Scale (fun n => 2*D n) ↔ Scale D := by
  constructor
  · intro h
    simpa using Magnitude.scale_half h
  intro h
  exact Magnitude.scaled h (Eventually.of_forall fun n => (min_le_right ..).trans
    (Nat.le_mul_of_pos_left _ (by decide)))

theorem sparse (ha : 0 < α) (hl : α ≤ 1) (hq : Sparsify.Geometric Q a) (ha' : 1 ≤ a)
    (hb : 0 < b) (hc : 0 < c) (hd : Short D) (r : ℕ) :
    Sharp α r (Joint.sparse (once D c) Q b) (2 ≤ b ∧ rate α c ≤ a*b^2 ∧ Scale D) := by
  apply sharp_of_window ha hl hb r (once_window hd.poly c) (half_sparse hb)
    (fun he => supported ha hl hq ha' he (hd.small _ _))
  rw [Mixed.admitted_doubled hc,interval,twice,admitted_iff ha (by positivity),
    mul_pow,Real.sq_sqrt (by positivity)]

theorem classical (ha : 0 < α) (hl : α ≤ 1) (hb : 0 < b) (hc : 0 < c)
    (ht : Mixed.Probes (once D c) b M) (hd : Short D) (r : ℕ) :
    Sharp α r M (2 ≤ b ∧ rate α c ≤ b^2 ∧ Scale D) := by
  apply sharp_of_window ha hl hb r (once_window hd.poly c) (half_transcripts hb ht)
    (fun he => transcripts ha hl he (hd.small _ _) ht)
  rw [Mixed.admitted_once hc,interval,admitted_iff ha hb.le]

theorem bounded (ha : 0 < α) (hl : α ≤ 1) (hb : 0 < b) (hc : 0 < c)
    (hL : 2 ≤ L) (hB : 1 ≤ B) (hd : Short D) (r : ℕ) :
    Sharp α r (Mixed.coherent (once D c) (Mixed.physical L B) b)
      (2 ≤ b ∧ rate α c ≤ b^2 ∧ Scale D) := by
  apply sharp_of_window ha hl hb r (once_window hd.poly c) (half_physical _ hb)
    (fun he => physical ha hl he (hd.small _ _) hL hB)
  rw [Mixed.admitted_doubled hc,interval,twice,admitted_iff ha hb.le]

theorem free (ha : 0 < α) (hl : α ≤ 1) (hb : 0 < b) (hc : 0 < c)
    (hd : PolynomiallyBounded D) (r : ℕ) :
    Sharp α r (Joint.full (once D c) b) (2 ≤ b ∧ Scale D) := by
  apply sharp_of_window ha hl hb r (once_window hd c) (half_full hb)
    (fun he => unrestricted α he (j := c) (fun _ _ _ hu => hu.2.le))
  have hu : Joint.active (once D c) =
      Magnitude.interval (fun n => 2*D n) (fun _ => True) := by
    ext n d
    constructor
    · rintro ⟨_,⟨_,he,rfl,rfl⟩,_⟩
      exact ⟨he,trivial⟩
    exact fun h => ⟨c,⟨D n,h.1,rfl,rfl⟩,hc⟩
  rw [hu,interval,twice,true_and]

end Coherent.Quotients.Fusion

end QGCT.Masking
