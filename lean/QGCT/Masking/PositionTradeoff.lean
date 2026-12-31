module

public import QGCT.Masking.PositionRequirements

/-!
# Exact tradeoff between the number and size of position pools

For arbitrary a(n) and h(n), allow 2^O(a(n)+n) pools of at most
2^(n-h(n)) positions. The two necessary conditions from masking
are jointly sufficient for majority reconstruction from ordinary
joint profiles. They are also necessary even under the stronger
hypothesis of a matching involution on each pool separately.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Filter Asymptotics

namespace Positions

variable {a h : ℕ → ℕ} {P : Pools} {f g : Tables}

def Reconstructible (P : Pools) : Prop :=
  ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧ ∀ᶠ n in atTop, Reconstructs (B n) (P n)

theorem Reconstructible.size (hr : Reconstructible P)
    (hm : ∀ᶠ n in atTop, Profiles (P n) (f n) (g n))
    (hg : PolynomiallyBounded (fun n => size (g n))) :
    PolynomiallyBounded (fun n => size (f n)) := by
  obtain ⟨B,hB,he⟩ := hr
  apply (reconstruction_poly hg hB).mono
  filter_upwards [he,hm] with n hn hp
  exact hn.size_le hp

theorem Reconstructible.price (hr : Reconstructible P)
    (hm : ∀ᶠ n in atTop, Profiles (P n) (f n) (g n))
    (hg : PolynomiallyBounded (fun n => batchSize (g n))) :
    PolynomiallyBounded (fun n => batchSize (f n)) := by
  obtain ⟨B,hB,he⟩ := hr
  apply (reconstruction_poly hg hB).mono
  filter_upwards [he,hm] with n hn hp
  exact hn.price_le hp

theorem Reconstructible.preserves (hr : Reconstructible P) :
    PreservesSize P ∧ PreservesPrice P :=
  ⟨fun _ _ hm => hr.size (Eventually.of_forall fun n => (hm n).profiles),
    fun _ _ hm => hr.price (Eventually.of_forall fun n => (hm n).profiles)⟩

theorem Required.realize (hr : Required a h) :
    ∃ P : Pools, Within a h P ∧ Reconstructible P := by
  obtain ⟨hs,C,hc⟩ := hr
  obtain ⟨e,he⟩ := hs.resolves
  let B (n : ℕ) := n+2+n^e
  have hh : ∀ᶠ n in atTop, ∃ F : Family n, F.card ≤ 2^((4*C+21)*(a n+n)) ∧
      (∀ U ∈ F, U.card ≤ 2^(n-h n)) ∧ Reconstructs (B n) F := by
    filter_upwards [he,hc,eventually_ge_atTop 2] with n hn hc h2
    apply exact_menu h2 (by omega) (Nat.le_add_right _ _) hc
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)).trans
      (hn.trans (Nat.pow_le_pow_left (Nat.le_add_left _ _) _))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  choose Q hq using hN
  let P : Pools := fun n => if hv : N ≤ n then Q n hv else ∅
  refine ⟨P,⟨⟨4*C+21,?_⟩,?_⟩,B,by unfold B;fun_prop,?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    simpa [P,hn] using (hq n hn).1
  · filter_upwards [eventually_ge_atTop N] with n hn
    simpa [P,hn] using (hq n hn).2.1
  filter_upwards [eventually_ge_atTop N] with n hn
  simpa [P,hn] using (hq n hn).2.2

theorem majority_iff (a h : ℕ → ℕ) :
    (∃ P : Pools, Within a h P ∧ Reconstructible P) ↔ Required a h := by
  refine ⟨?_,Required.realize⟩
  rintro ⟨P,hw,hp⟩
  exact Required.of_preservation hw (Or.inl hp.preserves.1)

theorem preservation_iff (a h : ℕ → ℕ) :
    (∃ P : Pools, Within a h P ∧ (PreservesSize P ∨ PreservesPrice P)) ↔ Required a h := by
  constructor
  · rintro ⟨P,hw,hp⟩
    exact Required.of_preservation hw hp
  intro hr
  obtain ⟨P,hw,hp⟩ := hr.realize
  exact ⟨P,hw,Or.inl hp.preserves.1⟩

/-- The second bound uses integer bit lengths, while the first is the
usual asymptotic moment threshold. No monotonicity is assumed. -/
theorem tradeoff (a h : ℕ → ℕ) :
    (∃ P : Pools, Within a h P ∧ PreservesSize P ∧ PreservesPrice P) ↔
      (fun n : ℕ => (n:ℝ) / Real.log n) =O[atTop] (fun n => ((2^(n-h n) : ℕ):ℝ)) ∧
      ∃ C : ℕ, ∀ᶠ n in atTop, h n ^ 2 ≤ C * (a n + n) * (Nat.log 2 n+1) := by
  rw [← scale_iff_bigO]
  change _ ↔ Required a h
  constructor
  · rintro ⟨P,hw,hs,_⟩
    exact Required.of_preservation hw (Or.inl hs)
  intro hr
  obtain ⟨P,hw,hp⟩ := hr.realize
  exact ⟨P,hw,hp.preserves⟩

end Positions

end QGCT.Masking
