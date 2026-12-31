module

public import QGCT.Masking.QueryMixedTail

/-!
# Joint preservation with a varying set of powers

The effective schedule keeps an order if it has at least one
positive cycle count below the precision cutoff. The simultaneous
tests at all larger counts may be retained. Each resource has its
own preservation equivalence.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Mixed

variable {U : Schedule} {j : ℕ} {b : ℝ} {f g : Tables} {R : Magnitude.Resource}

theorem finite_cover {s : ℕ → ℕ} {p : ℕ → ℕ → ℕ}
    (h : ∀ c, 0 < c → c ≤ j → PolynomiallyBounded (p c))
    (he : ∀ᶠ n in atTop, ∃ c, 0 < c ∧ c ≤ j ∧ s n ≤ p c n) :
    PolynomiallyBounded s := by
  suffices hh : ∃ q, PolynomiallyBounded q ∧ ∀ c, 0 < c → c ≤ j → ∀ n, p c n ≤ q n by
    obtain ⟨q,hq,hu⟩ := hh
    apply hq.mono
    filter_upwards [he] with n hn
    obtain ⟨c,hc,hl,hs⟩ := hn
    exact hs.trans (hu c hc hl n)
  clear he
  induction j with
  | zero => exact ⟨fun _ => 0,by fun_prop,fun _ _ _ => by omega⟩
  | succ j ih =>
    obtain ⟨q,hq,hu⟩ := ih (fun c hc h' => h c hc (Nat.le_succ_of_le h'))
    have hp := h (j+1) (by omega) le_rfl
    refine ⟨fun n => q n + p (j+1) n,by fun_prop,fun c hc hl n => ?_⟩
    rcases Nat.eq_or_lt_of_le hl with rfl|ht
    · exact Nat.le_add_left _ _
    exact (hu c hc (by omega) n).trans (Nat.le_add_right _ _)

theorem symm {n : ℕ} {x y : BooleanFunction n} (h : Reads U b n x y) :
    Reads U b n y x := by
  intro d c hc xs
  rw [abs_sub_comm]
  exact h d c hc xs

theorem join {r : ℕ → ℕ} (hb : 0 < b)
    (hu : ∀ᶠ n in atTop, 2*r n ∈ Uses U j n)
    (hc : ∀ c, 0 < c → c ≤ j → Magnitude.Preserves
      (Cycles.Normalized (fun n => {2*r n}) c b) R)
    (h : ∀ᶠ n in atTop, Reads U b n (f n) (g n))
    (hf : PolynomiallyBounded (fun n => R (f n))) :
    PolynomiallyBounded (fun n => R (g n)) := by
  let y (c : ℕ) : Tables := fun n => if c ∈ U n (2*r n) then g n else f n
  apply finite_cover (j := j) (p := fun c n => R (y c n))
  · intro c hp hl
    apply (hc c hp hl f (y c) ?_).mp hf
    filter_upwards [h] with n hn
    intro m hm xs
    obtain rfl : m = 2*r n := hm
    unfold y
    split_ifs with he
    · exact hn _ _ he xs
    rw [sub_self,abs_zero,zero_div]
    positivity
  filter_upwards [hu] with n hn
  obtain ⟨c,he,hp,hl⟩ := hn
  exact ⟨c,hp,hl,by simp [y,he]⟩

theorem glue {r : ℕ → ℕ} (hb : 0 < b)
    (hu : ∀ᶠ n in atTop, 2*r n ∈ Uses U j n)
    (hc : ∀ c, 0 < c → c ≤ j → Cycles.Both
      (Cycles.Normalized (fun n => {2*r n}) c b)) :
    Cycles.Both (Reads U b) := by
  have hh (R : Magnitude.Resource)
      (hp : ∀ c, 0 < c → c ≤ j → Magnitude.Preserves
        (Cycles.Normalized (fun n => {2*r n}) c b) R) :
      Magnitude.Preserves (Reads U b) R :=
    fun _ _ h => ⟨join hb hu hp h,join hb hu hp (h.mono fun _ => symm)⟩
  exact ⟨hh _ (fun c hp hl => (hc c hp hl).1),hh _ (fun c hp hl => (hc c hp hl).2)⟩

def Clear (b : ℝ) (j : ℕ) :=
  ∀ c, 0 < c → c ≤ j → 2^(c+1) < b^2 ∨ Odd c ∧ 2^(c+1) ≤ b^2

theorem sufficient (hb : 0 < b) (he : Clear b j) (hu : Magnitude.Enough (Uses U j)) :
    Cycles.Both (Reads U b) := by
  obtain ⟨r,hr,hm⟩ := Magnitude.enough_iff.mp hu
  apply glue hb hm
  intro c hp hl
  rw [Cycles.normalized_eq]
  apply Cycles.sufficient hp (Magnitude.enough_iff.mpr ⟨r,hr,Eventually.of_forall fun _ => rfl⟩)
  exact (he c hp hl).imp (Cycles.lt_iff hp hb).mpr
    (fun h => ⟨h.1,(Cycles.le_iff hp hb).mpr h.2⟩)

theorem classify (hb : 0 < b) (he : Clear b j) (hw : b^2 < 2^(j+2)) (hU : Capped U j) :
    (Magnitude.Preserves (Reads U b) size ↔ Magnitude.Enough (Uses U j)) ∧
    (Magnitude.Preserves (Reads U b) batchSize ↔ Magnitude.Enough (Uses U j)) :=
  ⟨⟨fun h => required hU hb hw (.inl h),fun h => (sufficient hb he h).1⟩,
    ⟨fun h => required hU hb hw (.inr h),fun h => (sufficient hb he h).2⟩⟩

end Coherent.Mixed

end QGCT.Masking
