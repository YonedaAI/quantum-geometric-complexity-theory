module

public import QGCT.Masking.QueryQuotientTransfer

/-!
# Obstructions from the ambient cube and from the quotient

Any one resource-preservation theorem bounds the price class of
all targets with cheaply realized reference tables. Apply this both
to the original dimensions and to the fully unrestricted quotient.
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

open QGCT.Voting

variable {P S : ℕ → ℕ} {U : ℕ → Set ℕ} {L : Tests N}

def Restricted (N : ℕ → ℕ) (L : Tests N) :=
  ∀ F G : Family N, (∀ᶠ j in atTop, L j (F j) (G j)) → Small size G → Small batchSize F

def Keeps (M N : ℕ → ℕ) (r : ℕ) (L : Tests N) :=
  Preserves size M N r L ∨ Preserves batchSize M N r L

def structural (M : ℕ → ℕ) (r : ℕ) (L : Tests N) : Tests N :=
  fun j f g => Tree (M j) r g ∧ L j f g

theorem Small.price (h : Small size F) : Small batchSize F := by
  unfold Small at *
  exact h.mono_of_le fun _ => Nat.ceil_le.mpr (maximum_complexity _)

theorem Keeps.restrict (h : Keeps M N r L) : Restricted N (structural M r L) := by
  intro F G hu hg
  rcases h with h|h
  · exact ((h F G hu).mpr hg).price
  exact (h F G hu).mpr hg.price

theorem drop (hm : PolynomiallyBounded M) (hp : PolynomiallyBounded P)
    (h : Keeps M (fun j => M j + P j) r (Reads _ U c e)) : Restricted M (Reads M U c e) := by
  intro F G hu hg
  apply (price.padded (F := F) hm hp).mpr
  apply h.restrict _ (fun j => pad (P j) (G j)) _ ((gate.padded hm hp).mp hg)
  filter_upwards [hu] with j hj
  refine ⟨padded ..,fun d hd => ?_⟩
  obtain ⟨Q,hQ⟩ := front_chart (M j) (P j)
  rw [pad,pad,← hQ,Q.near_iff]
  exact hj _ hd

theorem log_poly (hn : PolynomiallyBounded N) (hf : Small batchSize F) :
    PolynomiallyBounded (fun j => classExponent (N j) (batchSize (F j))) := by
  unfold Small at hf
  exact (show PolynomiallyBounded (fun j => 289*(N j + batchSize (F j)+1)^3)
    by fun_prop).mono_of_le fun _ => classExponent_le _ _

theorem Restricted.capacity (h : Restricted N L) (hn : PolynomiallyBounded N)
    (hs : PolynomiallyBounded S)
    (hu : ∀ᶠ j in atTop, ∃ u v, size v ≤ S j ∧ L j u v) :
    ∃ D, PolynomiallyBounded D ∧ ∀ᶠ j in atTop, ∀ f g,
      size g ≤ S j → L j f g → classExponent (N j) (batchSize f) < D j := by
  let A j := {f | ∃ g, size g ≤ S j ∧ L j f g}
  have hw (j) : ∃ f g, (A j).Nonempty → size g ≤ S j ∧ L j f g ∧
      ∀ u ∈ A j, classExponent (N j) (batchSize u) ≤ classExponent (N j) (batchSize f) := by
    by_cases hj : (A j).Nonempty
    · obtain ⟨f,⟨g,hg,he⟩,hm⟩ := Set.exists_max_image _ (fun x => classExponent (N j) (batchSize x))
        (Set.toFinite _) hj
      exact ⟨f,g,fun _ => ⟨hg,he,hm⟩⟩
    exact ⟨Noise.emptyTable _,Noise.emptyTable _,fun h => (hj h).elim⟩
  choose F G hw using hw
  have hv := hu.mono fun j hj => hw j hj
  have hg : Small size G := hs.mono (hv.mono fun _ hh => hh.1)
  have hf := h F G (hv.mono fun _ hh => hh.2.1) hg
  have hd := log_poly hn hf
  refine ⟨fun j => classExponent (N j) (batchSize (F j))+1,by fun_prop,?_⟩
  filter_upwards [hv] with j hj
  exact fun _ g hg h => Nat.lt_succ_of_le (hj.2.2 _ ⟨g,hg,h⟩)

end Coherent.Quotients

end QGCT.Masking
