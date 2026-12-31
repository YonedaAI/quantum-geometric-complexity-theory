module

public import QGCT.Masking.QueryDenseBranches

/-!
# One edit sphere across arithmetic places and physical probes

All active places with at least c cycles are controlled simultaneously.
A single unrestricted coherent test on c-fold rows still sees every
point of the sphere.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField Noise Filter
open scoped Classical

namespace Coherent.Dense

variable {n m c d k t : ℕ} {b z a : ℝ}

def Tail (g : BooleanFunction n) (m c d : ℕ) (z : ℝ) :=
  ∀ j ≥ c, Quiet g m j d z

variable {f g : BooleanFunction n}

theorem Tail.adaptive (h : Tail g m c d z) (hb : 0 < b) (hz : 0 < z) (he : edits f g ≤ m)
    (hk : k ≤ d) (ht : (2:ℝ)^k ≤ (z/b)^n) (j : ℕ) (hj : c ≤ j) :
    Cycles.Adaptive f g j k (1/b^n) :=
  (h j hj).adaptive hb hz he hk ht

theorem Tail.branches (h : Tail g m c d z) (hb : 0 < b) (hz : b < z) (he : edits f g ≤ m)
    (hk : 2*k ≤ d) {j : ℕ} (hj : c ≤ j) {E : Experiment n k}
    (hE : 1/b^n < distance E j g f) {q : ℕ} {p : ℕ → ℕ} (hp : Branches E q p) :
    n * Real.log (z/b) < (q + 2*k + ∑ i ∈ range k, p i:ℕ) * Real.log 2 :=
  (h j hj).branching hb hz he hk hE hp

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s u : CosetSection H)

def places (H : Subgroup (Gal(Extension K p l / K))) (c : ℕ) (D : ℕ → ℕ)
    (n r : ℕ) := {P : Place K | Magnitude.active H P →
      r ≤ D n ∧ c ≤ Nat.gcd H.index (degree P)}

theorem Tail.local_close {D : ℕ → ℕ} (ht : Tail g m c d z) (hz : 0 < z)
    (hd : D n ≤ d) (he : edits f g ≤ m) :
    Mixed.places h s u (places H c D) z n f g := by
  rw [Mixed.places_eq h s u _ hz]
  rintro r _ ⟨P,hP,hA,rfl⟩ xs
  obtain ⟨hr,hc⟩ := hP hA
  exact (ht _ hc).normal he (hr.trans hd) xs

variable {D : ℕ → ℕ} {G : Tables}

theorem Profile.local_close (hp : Profile G D c t a b z) (hz : 0 < z) :
    ∀ᶠ n in atTop, ∀ f, edits f (G n) ≤ ⌊a^n⌋₊ →
      Mixed.places h s u (places H c D) z n f (G n) := by
  filter_upwards [hp.high] with n hn
  exact fun _ he => Tail.local_close h s u hn hz (Nat.le_add_right ..) he

theorem Profile.classical (hp : Profile G D c t a b z) (hb : 0 < b) (hz : b < z)
    {r : ℕ → ℕ} (hd : ∀ᶠ n in atTop, r n ≤ D n + 2*t)
    (hr : ∀ L, ∀ᶠ n in atTop, L*r n ≤ n) :
    ∀ᶠ n in atTop, ∀ f, edits f (G n) ≤ ⌊a^n⌋₊ →
      ∀ j ≥ c, Cycles.Adaptive f (G n) j (r n) (1/b^n) := by
  filter_upwards [hp.high,hd,Mixed.subexp hr ((one_lt_div hb).mpr hz)] with n hn hl hh
  exact fun _ he => Tail.adaptive hn hb (hb.trans hz) he hl hh

end Coherent.Dense

end QGCT.Masking
