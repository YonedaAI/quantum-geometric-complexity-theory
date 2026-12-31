module

public import QGCT.Masking.QueryQuotientGap

/-!
# Pooling measurements when only the reference has a quotient tree

The upper property can be localized to an arbitrary set of widths by
replacing inactive pairs by zero. This permits the active source to
vary freely with width and requires no structure from the challenger.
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

def Upper (α : ℝ) (U : ℕ → Set ℕ) (M : Magnitude.Tests) :=
  ∀ r K, Scale K → ∀ f g : Tables,
    (∀ᶠ n in atTop, f n = g n ∨
      Tree (width α n) r (g n) ∧ 2*K n ∈ U n ∧ M n (f n) (g n)) → Noise.Comparable f g

def Lower (α : ℝ) (U : ℕ → Set ℕ) (M : Magnitude.Tests) :=
  ∃ a : ℝ, 1 < a ∧ ∃ D : ℕ → ℕ, PolynomiallyBounded D ∧
    ∀ᶠ n in atTop, ∀ (P : Chart n (width α n)) f g,
      Signed (U n) f g → Band f g (D n) (a^width α n) → M n (f ∘ P.drop) (g ∘ P.drop)

structure Criterion (α : ℝ) (U : ℕ → Set ℕ) (M : Magnitude.Tests) : Prop where
  upper : Upper α U M
  lower : Lower α U M

def retain (S : ℕ → Prop) (f : Tables) : Tables :=
  fun n => if S n then f n else Noise.emptyTable n

theorem resume (S : ℕ → Prop) (f g : Tables)
    (h : ∀ᶠ n in atTop, ¬ S n → f n = g n) (R : Magnitude.Resource)
    (he : ∀ n, R (Noise.emptyTable n) ≤ 1)
    (hp : Small R (retain S f) ↔ Small R (retain S g)) : Small R f ↔ Small R g := by
  have hl (v : Tables) (hc : Small R v) : Small R (retain S v) := by
    unfold Small at *
    apply (show PolynomiallyBounded (fun n => R (v n)+1) by fun_prop).mono_of_le
    intro n
    dsimp only
    unfold retain
    split_ifs
    · exact Nat.le_succ _
    exact (he _).trans (Nat.le_add_left ..)
  have hr (v w : Tables) (ht : ∀ᶠ n in atTop, ¬ S n → v n = w n)
      (hv : Small R v) (hw : Small R (retain S w)) : Small R w := by
    unfold Small at *
    apply (show PolynomiallyBounded (fun n => R (v n) + R (retain S w n)) by fun_prop).mono
    filter_upwards [ht] with n hn
    unfold retain
    split_ifs with hs
    · exact Nat.le_add_left ..
    rw [← hn hs]
    exact Nat.le_add_right ..
  exact ⟨fun hh => hr f g h hh (hp.mp (hl _ hh)),
    fun hh => hr g f (h.mono fun _ hn hl => (hn hl).symm) hh (hp.mpr (hl _ hh))⟩

theorem localize (hl : α ≤ 1)
    (h : ∀ r K, Scale K → ∀ f g : Tables,
      (∀ᶠ n in atTop, Tree (width α n) r (g n) ∧
        (f n = g n ∨ 2*K n ∈ U n ∧ M n (f n) (g n))) → Noise.Comparable f g) :
    Upper α U M := by
  intro r K hK f g hh
  let S n := f n ≠ g n
  have he : ∀ᶠ n in atTop, ¬ S n → f n = g n := Eventually.of_forall fun _ => not_not.mp
  have hw := h r K hK (retain S f) (retain S g) (by
    filter_upwards [hh] with n hn
    unfold retain
    split_ifs with hs
    · have hu := hn.resolve_left hs
      exact ⟨hu.1,Or.inr hu.2⟩
    exact ⟨Tree.fixed (P := (chart_of_le (within hl n)).some) (fun _ _ _ => rfl) _,Or.inl rfl⟩)
  exact ⟨resume S f g he size zero_size hw.1,resume S f g he batchSize
    (fun n => Nat.ceil_le.mpr ((QGCT.Voting.maximum_complexity _).trans
      (Nat.cast_le.mpr (zero_size n)))) hw.2⟩

theorem Upper.combine (h : Upper α U M) (k : Upper α V M) : Upper α (union U V) M := by
  intro r K hK f g he
  let w : Tables := fun n => if 2*K n ∈ U n then g n else f n
  have hw : Noise.Comparable f w := by
    apply h r K hK
    filter_upwards [he] with n hn
    unfold w
    split_ifs with hU
    · exact hn.imp_right fun hh => ⟨hh.1,hU,hh.2.2⟩
    exact Or.inl rfl
  have hv : Noise.Comparable w g := by
    apply k r K hK
    filter_upwards [he] with n hn
    unfold w
    split_ifs with hU
    · exact Or.inl rfl
    exact hn.imp_right fun hh => ⟨hh.1,Or.resolve_left hh.2.1 hU,hh.2.2⟩
  exact ⟨hw.1.trans hv.1,hw.2.trans hv.2⟩

theorem Upper.weaken (h : Upper α V M) (hu : ∀ n, U n ⊆ V n)
    (hm : ∀ n f g, N n f g → M n f g) : Upper α U N :=
  fun r K hK f g he => h r K hK f g (he.mono fun n hn =>
    hn.imp_right fun hh => ⟨hh.1,hu n hh.2.1,hm _ _ _ hh.2.2⟩)

end Coherent.Quotients.Fusion

end QGCT.Masking
