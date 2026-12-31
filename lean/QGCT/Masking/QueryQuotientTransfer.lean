module

public import QGCT.Masking.QueryQuotientCore

/-!
# From quotient precision to a two-sided ambient comparison

Only one member of the pair needs to satisfy the structural promise.
The other member is arbitrary. The cost comparison is symmetric.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients

open Noise (diff combine)

variable {n m r c t d k : ℕ} {f g : BooleanFunction n} {u v : BooleanFunction m}
    {ε : ℝ}

open Magnitude (Resource)

variable {R : Resource} {N M T : ℕ → ℕ} {F G : Family N} {e : ℕ → ℝ}

theorem chart_of_le (h : m ≤ n) : Nonempty (Chart n m) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨P,_⟩ := front_chart m p
  exact ⟨P⟩

theorem Near.restrict (h : Near f g c (2*t) ε) (x : BitString n) :
    Near (Noise.diff f x) (Noise.diff g x) c (2*(t/2)) ε := by
  have hu := h.lower (Nat.mul_div_le t 2)
  rw [two_mul] at hu
  exact hu.diff _

theorem Transfers.shared (hc : Transfers R M c e) (hR : Regular R)
    (hn : PolynomiallyBounded N) (hm : PolynomiallyBounded M) (hN : ∀ j, M j ≤ N j)
    (ht : Scale T) (hs : ∀ᶠ j in atTop, Shared (M j) r (F j) (G j))
    (h : ∀ᶠ j in atTop, Near (F j) (G j) c (2*T j) (e j))
    (hg : Small R G) : Small R F := by
  induction r generalizing T F G with
  | zero =>
    have hC (j) : ∃ P : Chart (N j) (M j), Shared (M j) 0 (F j) (G j) →
        P.Fixed (F j) ∧ P.Fixed (G j) := by
      by_cases h : Shared (M j) 0 (F j) (G j)
      · obtain ⟨P,hP⟩ := h
        exact ⟨P,fun _ => hP⟩
      exact ⟨(chart_of_le (hN j)).some,fun hu => (h hu).elim⟩
    choose P hP using hC
    have hw := hs.mono (fun j hj => hP j hj)
    apply (hR.fixed hn hm P (hw.mono fun _ hh => hh.1)).mpr
    exact hc T ht _ _ ((h.and hw).mono fun _ hh => hh.1.descend hh.2.1 hh.2.2)
      ((hR.fixed hn hm P (hw.mono fun _ hh => hh.2)).mp hg)
  | succ r ih =>
    apply hR.from_steps hn
    intro x hx
    exact ih (Sparsify.divide ht (by decide : 0 < 2))
      (hs.mono fun j hj => hj _ (hx j)) (h.mono fun j hj => hj.restrict (x j))
      (hR.step_small hn hg x)

abbrev Tests (N : ℕ → ℕ) := (j : ℕ) → BooleanFunction (N j) → BooleanFunction (N j) → Prop

def Preserves (R : Resource) (M N : ℕ → ℕ) (r : ℕ) (L : Tests N) :=
  ∀ F G : Family N, (∀ᶠ j in atTop, Tree (M j) r (G j) ∧ L j (F j) (G j)) →
    (Small R F ↔ Small R G)

def Reads (N : ℕ → ℕ) (U : ℕ → Set ℕ) (c : ℕ) (e : ℕ → ℝ) : Tests N :=
  fun j f g => ∀ d ∈ U j, Near f g c d (e j)

variable {U : ℕ → Set ℕ}

theorem Transfers.ambient (hc : Transfers R M (c+1) e) (hR : Regular R)
    (hn : PolynomiallyBounded N) (hm : PolynomiallyBounded M) (hN : ∀ j, M j ≤ N j)
    (hu : Magnitude.Enough U) (he : ∀ᶠ j in atTop, Allows (N j) (e j)) (r : ℕ) :
    Preserves R M N r (Reads N U (c+1) e) := by
  obtain ⟨T,ht,hT⟩ := Magnitude.enough_iff.mp hu
  obtain ⟨d,hd⟩ := (Sparsify.divide ht (show 0 < 2^r by positivity)).resolves_even
  intro F G h
  have hw := (h.and hT).mono fun _ hj => hj.1.2 _ hj.2
  have hs : ∀ᶠ j in atTop, Shared (M j) (r+1) (F j) (G j) := by
    filter_upwards [h,he,hw,hd] with j hj hl hw' hd'
    have hl' : 1 ≤ T j / 2^r := hd'.pos
    have hz : 2^r ≤ T j := by simpa using (Nat.le_div_iff_mul_le (by positivity)).mp hl'
    exact hw'.shared hz hl hj.1
  exact ⟨hc.shared hR hn hm hN ht (hs.mono fun _ hh => hh.symm) (hw.mono fun _ hh => hh.symm),
    hc.shared hR hn hm hN ht hs hw⟩

end Coherent.Quotients

end QGCT.Masking
