module

public import QGCT.Masking.QueryProjectiveMoments

/-!
# The same cost criterion with structurally recognizable quotients

The projective promise lies between consecutive ordinary depth
promises. It is invariant under acceptance comparisons that see one
sufficiently large even order, even when the observed power is even.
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


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

def PhaseRetains (R : Resource) (α : ℝ) (A : ℕ → ℕ) (r : ℕ) (M : Magnitude.Tests) :=
  ∀ f g : Tables, (∀ᶠ n in atTop, PhaseTree (width α n) r (g n) ∧ M n (f n) (g n)) →
    (Fits A (fun n => R (f n)) ↔ Fits A (fun n => R (g n)))

theorem Retains.phase (h : Retains R α A (r+1) M) : PhaseRetains R α A r M :=
  fun f g hh => h f g (hh.mono fun _ hn => ⟨hn.1.tree,hn.2⟩)

theorem PhaseRetains.ordinary (h : PhaseRetains R α A r M) : Retains R α A r M :=
  fun f g hh => h f g (hh.mono fun _ hn => ⟨hn.1.phase,hn.2⟩)

theorem Classification.phase {P : Prop} (h : ∀ r, Classification α A r M P) (r : ℕ) :
    (PhaseRetains size α A r M ↔ P) ∧ (PhaseRetains batchSize α A r M ↔ P) :=
  ⟨⟨fun hh => (h r).gates.mp hh.ordinary,fun hp => ((h (r+1)).gates.mpr hp).phase⟩,
    ⟨fun hh => (h r).prices.mp hh.ordinary,fun hp => ((h (r+1)).prices.mpr hp).phase⟩⟩

theorem Profile.phase (h : Profile α U M) (ha : 0 < α) (hl : α ≤ 1) (hA : Base A) (r : ℕ) :
    (PhaseRetains size α A r M ↔ Coverage A (Magnitude.depth U)) ∧
    (PhaseRetains batchSize α A r M ↔ Coverage A (Magnitude.depth U)) :=
  Classification.phase (fun r => (h.classify ha hl hA r).iff (load_iff hA)) r

theorem recognizes (hs : Mixed.Sees W b M) (hb : 2 ≤ b) :
    ∀ᶠ n in atTop, ∀ f g, M n f g → ∀ t c, c+1 ∈ W n (2*t) →
      ∀ m r, 2^r ≤ t → (PhaseTree m r f ↔ PhaseTree m r g) ∧
        (Odd (c+1) → (Tree m r f ↔ Tree m r g)) := by
  filter_upwards [hs,allowed hb] with n hn hh
  intro f g hm t c hc m r ht
  have hu : Near f g (c+1) (2*t) (error b n) := by
    rw [near_iff]
    have hv : error b n * (2^n)^(c+1) = 2*(2^(c+1)/b)^n := by
      rw [error,div_pow,Dense.swapped (2:ℝ) n (c+1),one_div,mul_assoc,inv_mul_eq_div]
    rw [hv]
    exact hn f g hm _ _ hc
  exact hu.recognizes ht hh m

theorem sparse_recognizes (hb : 2 ≤ b) :
    ∀ᶠ n in atTop, ∀ f g, Joint.sparse W Q b n f g → ∀ t c, c+1 ∈ W n t →
      ∀ m r, 2^(r+1) ≤ t → (PhaseTree m r f ↔ PhaseTree m r g) ∧
        (Odd (c+1) → (Tree m r f ↔ Tree m r g)) := by
  filter_upwards [allowed hb] with n hn
  intro f g hm t c hc m r ht
  have hu := (observed (hm t _ hc)).close (2*(t/2)) (Nat.mul_div_le ..)
  exact hu.recognizes (split_order ht) hn m

end Coherent.Quotients.Fusion

end QGCT.Masking
