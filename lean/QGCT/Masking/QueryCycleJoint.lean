module

public import QGCT.Masking.QueryCyclePaths

/-!
# Closure of the precision criterion under simultaneous observations

The accepted relation can be an intersection of different kinds of
measurements. Each uses its own schedule, so the source supplying a
useful order may change infinitely often. The negative direction uses
one pair of functions for every comparison at the same width.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Mixed

variable {U V : Schedule} {b : ℝ} {T S : Magnitude.Tests}

def together (U V : Schedule) : Schedule := fun n d => U n d ∪ V n d

def pair (T S : Magnitude.Tests) : Magnitude.Tests := fun n f g => T n f g ∧ S n f g

theorem high_capped.together (hu : high_capped U b) (hv : high_capped V b) :
    high_capped (Mixed.together U V) b := by
  obtain ⟨D,hD,hd⟩ := hu
  obtain ⟨E,hE,he⟩ := hv
  refine ⟨fun n => D n + E n,by fun_prop,?_⟩
  filter_upwards [hd,he] with n hu hv
  rintro d c (hc|hc) hp hi
  · exact (hu _ _ hc hp hi).trans (Nat.le_add_right ..)
  exact (hv _ _ hc hp hi).trans (Nat.le_add_left ..)

theorem Tolerates.together (ht : Tolerates U b T) (hs : Tolerates V b S) :
    Tolerates (Mixed.together U V) b (pair T S) := by
  intro a ha
  filter_upwards [ht a ha,hs a ha] with n hu hv
  intro f g he hm
  constructor
  · apply hu f g _ (fun d c hc => hm d c (.inl hc))
    rintro d ⟨c,hc,h⟩
    exact he d ⟨c,.inl hc,h⟩
  apply hv f g _ (fun d c hc => hm d c (.inr hc))
  rintro d ⟨c,hc,h⟩
  exact he d ⟨c,.inr hc,h⟩

theorem Sees.together (ht : Sees U b T) (hs : Sees V b S) :
    Sees (Mixed.together U V) b (pair T S) := by
  filter_upwards [ht,hs] with n hu hv
  rintro f g ⟨h,h'⟩ d c (hc|hc)
  · exact hu _ _ h d c hc
  exact hv _ _ h' d c hc

theorem Compatible.together (ht : Compatible U b T) (hs : Compatible V b S) :
    Compatible (Mixed.together U V) b (pair T S) :=
  ⟨ht.sees.together hs.sees,ht.tolerates.together hs.tolerates,ht.capped.together hs.capped⟩

theorem reads (hb : 0 < b) (hu : high_capped U b) : Compatible U b (Reads U b) := by
  refine ⟨Eventually.of_forall ?_,fun a ha => Eventually.of_forall ?_,hu⟩
  · intro n f g h d c hc
    apply Cycles.Close.double
    intro xs
    exact (Cycles.normalize ..).mp (h d c hc xs)
  intro n f g _ h d c hc xs
  exact (h d c hc xs).trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hb.le ha.le n))

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

theorem local_tests {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H) (W : ℕ → ℕ → Set (Place K))
    (hb : 0 < b) (hu : high_capped (cycles H W) b) :
    Compatible (cycles H W) b (places h s t W b) := by
  rw [places_eq h s t W hb]
  exact reads hb hu

end Coherent.Mixed

end QGCT.Masking
