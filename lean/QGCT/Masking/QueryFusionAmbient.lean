module

public import QGCT.Masking.QueryFusionProfiles

/-!
# A common low-precision obstruction for all measurement channels

The same hard sequence is close to zero for every coherent experiment
in the indicated window. This includes every arithmetic entry and
every adaptive classical transcript at those powers and times.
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


def Half (W : Schedule) (b : ℝ) : Magnitude.Tests := fun n f g =>
  ∀ t, ∀ c ∈ W n t, Free.Agrees f g c t (1/(2*b^n))

def Covered (W : Schedule) (b : ℝ) (M : Magnitude.Tests) :=
  ∀ᶠ n in atTop, ∀ f g, Half W b n f g → M n f g

theorem Covered.combine (h : Covered W b M) (k : Covered X b N) :
    Covered (Mixed.together W X) b (pair M N) := by
  filter_upwards [h,k] with n hn hm
  intro f g hh
  exact ⟨hn f g (fun t c hc => hh t c (.inl hc)),hm f g (fun t c hc => hh t c (.inr hc))⟩

theorem Covered.failure (h : Covered W b M) (hl : α ≤ 1)
    (hw : Free.Window W) (hb : 0 < b) (he : b < 2) (r : ℕ) :
    ¬ Keeps (width α) id r M := by
  intro hs
  obtain ⟨f,hf,hh⟩ := Free.sparse hw hb he
  apply hf
  apply hs.restrict f Noise.emptyTable
  · filter_upwards [h,hh] with n hn hu
    exact ⟨Tree.fixed (P := (chart_of_le (within hl n)).some) (fun _ _ _ => rfl) _,
      hn _ _ hu⟩
  exact (show PolynomiallyBounded (fun _ => 1) by fun_prop).mono_of_le zero_size

theorem half_full (hb : 0 < b) : Covered W b (Joint.full W b) := by
  refine Eventually.of_forall fun n f g hh t c hc => (hh t c hc).mono ?_
  exact one_div_le_one_div_of_le (by positivity)
    (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem half_sparse (hb : 0 < b) : Covered W b (Joint.sparse W Q b) := by
  filter_upwards [half_full (W := W) hb] with n hn
  exact fun f g h t c hc E _ => hn f g h t c hc E

theorem half_transcripts (hb : 0 < b) (ht : Mixed.Probes W b M) : Covered W b M := by
  filter_upwards [half_sparse (W := W) (Q := fun _ => 0) hb] with n hn
  exact fun f g h => ht.high n f g fun t c hc => (hn f g h t c hc).adaptive

theorem half_physical (A : Mixed.Families) (hb : 0 < b) :
    Covered W b (Mixed.coherent W A b) := by
  filter_upwards [half_full (W := W) hb] with n hn
  exact fun f g h t c hc E _ => (hn f g h t c hc).symm E

theorem half_entries (hb : 0 < b) : Covered W b (Mixed.Reads W b) := by
  refine Eventually.of_forall fun n f g h d c hc xs => ?_
  have ho : Cycles.Outcomes (fun _ : Experiment n d => True) f g c (1/(2*b^n)) :=
    fun E _ => (h d c hc).symm E
  have hx := ho.close (fun _ _ => trivial) (Nat.le_mul_of_pos_left d (by decide : 0<2)) xs
  rw [div_le_iff₀ (by positivity)]
  apply hx.trans_eq
  field_simp

theorem once_window (hd : PolynomiallyBounded D) (c : ℕ) : Free.Window (Mixed.once D c) := by
  refine ⟨fun n => D n+c,by fun_prop,Eventually.of_forall ?_⟩
  rintro n _ _ ⟨rfl,rfl⟩ _
  exact ⟨Nat.le_add_right ..,Nat.le_add_left ..⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
