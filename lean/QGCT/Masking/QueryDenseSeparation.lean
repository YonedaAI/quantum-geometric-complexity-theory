module

public import QGCT.Masking.QueryDenseLocal

/-!
# A single simultaneous separation at every sufficiently large width

The choice of constant query count is independent of the polynomial
order envelope. The same easy reference serves all covered arithmetic
places, every sublinear classical adaptive experiment, and every
coherent experiment below the branching threshold.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField Noise Filter
open scoped Classical

namespace Coherent.Dense

variable {n m c t : ℕ} {a b z v : ℝ} {D : ℕ → ℕ} {G : Tables}

structure Sphere (g : BooleanFunction n) (m c t d : ℕ) (b z v : ℝ) : Prop where
  size : 2*m ≤ 2^n
  many : 2^m ≤ #(sphere g m)
  few : (weak n v).ncard ≤ 2^(m/2)
  hard : ∃ f, edits f g = m ∧ Strong f v
  blind : ∀ (I : Type) [Fintype I] (P : Panel n I) (cycles : I → ℕ),
    16*m*work P cycles < 2^n →
    ∃ f, edits f g = m ∧ Strong f v ∧ ∀ i, distance (P.test i) (cycles i) g f < P.gap i
  tail : Tail g m c (d+2*t) z
  available : Detects g m c t b

theorem Profile.spheres (hp : Profile G D c t a b z) (hv : 1 < v) (he : v^2 < a)
    (ha : a < 2) : ∀ᶠ n in atTop, Sphere (G n) ⌊a^n⌋₊ c t (D n) b z v := by
  filter_upwards [hp.small,rare hv he ha (by decide : 0 < 2),hp.hard hv he ha,
    hp.blind hv he ha,hp.high,hp.separates] with n hn hr hh hl ht hd
  exact ⟨hn,sphere_large _ hn,hr,hh,hl,ht,hd⟩

theorem spheres (hc : 2 ≤ c) (hb : 1 < b) (he : b^2 < 2^(c+1)) :
    ∃ z a : ℝ, b < z ∧ 1 < a ∧ a < 2 ∧ ∃ t : ℕ, 0 < t ∧
      ∀ D, PolynomiallyBounded D → ∃ g : Tables,
        PolynomiallyBounded (fun n => size (g n)) ∧
        ∀ v : ℝ, 1 < v → v^2 < a →
          ∀ᶠ n in atTop, Sphere (g n) ⌊a^n⌋₊ c t (D n) b z v := by
  obtain ⟨z,a,hz,ha,hl,t,ht,h⟩ := separate hc hb he
  refine ⟨z,a,hz,ha,hl,t,ht,?_⟩
  intro D hd
  obtain ⟨g,hg⟩ := h D hd
  exact ⟨g,hg.easy,fun _ hv he => hg.spheres hv he hl⟩

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s u : CosetSection H)

theorem Sphere.simultaneous {g : BooleanFunction n} (hs : Sphere g m c t (D n) b z v)
    (hb : 0 < b) (hz : b < z) :
    ∃ E : Experiment n t, ∀ f, edits f g = m →
      1/b^n < distance E c g f ∧
      Mixed.places h s u (places H c D) z n f g ∧
      (∀ j ≥ c, ∀ k ≤ D n + 2*t, (2:ℝ)^k ≤ (z/b)^n →
        Cycles.Adaptive f g j k (1/b^n)) ∧
      (∀ j ≥ c, ∀ k, 2*k ≤ D n + 2*t → ∀ F : Experiment n k, 1/b^n < distance F j g f →
        ∀ q p, Branches F q p →
          n * Real.log (z/b) < (q + 2*k + ∑ i ∈ range k, p i:ℕ) * Real.log 2) := by
  obtain ⟨E,hE⟩ := hs.available
  refine ⟨E,fun f hf => ⟨hE _ hf,hs.tail.local_close h s u (hb.trans hz) (Nat.le_add_right ..)
    hf.le,?_,?_⟩⟩
  · exact fun _ hj _ hk ht => hs.tail.adaptive hb (hb.trans hz) hf.le hk ht _ hj
  exact fun _ hj _ hk _ hF _ _ hp => hs.tail.branches hb hz hf.le hk hj hF hp

end Coherent.Dense

end QGCT.Masking
