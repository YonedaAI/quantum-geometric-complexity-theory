module

public import QGCT.Masking.NoiseDimension
public import QGCT.Masking.NoiseScale

/-!
# A logarithmic position budget for error in the tensor entries

Let E be the entry error before division by the number of rows.
The earlier E² budget can be replaced by 8 k E when E ≤ 2^k
and k > 0. The mild side condition E² < twice the number of rows
ensures at least one common pattern for the conditioning step.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Filter

namespace Noise

variable {n d m r k L B : ℕ} {f g : BooleanFunction n} {ε : ℝ}

theorem EntryClose.symm (h : EntryClose f g d ε) : EntryClose g f d ε := by
  intro m hm xs
  rw [abs_sub_comm]
  exact h m hm xs

theorem EntryClose.bias_bound (h : EntryClose f g d ε) {S : Finset (BitString n)}
    (hs : #S ≤ d) (y : BitString n → Bool) :
    |(bias (translates f) (translates g) S y : ℝ)| ≤ ε * 2^n := by
  obtain ⟨ℓ,hℓ,xs,he⟩ := bias_moment f g S y
  rw [he]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mp (h _ (hℓ.trans hs) xs)

theorem EntryClose.log_condition (h : EntryClose f g d ε) (hL : 0 < L)
    (he : ε * 2^n ≤ 2^L) (hr : 8 * (L:ℝ) * (ε * 2^n) ≤ r)
    (hs : (ε * 2^n)^2 < 2 * 2^n) (hc : r + 1 + m ≤ d) :
    ∃ A C : Finset (BitString n), Conditioned.Equal f g A C m ∧
      (fun _ => false) ∈ A ∧ C.Nonempty := by
  obtain ⟨A,C,ha,ht,he⟩ := parity_branch (fun S hS => h.bias_bound hS)
    hL he hr (by simpa [BitString] using hs) hc
  exact he.condition ha ht

theorem EntryClose.log_transfer (h : EntryClose f g d ε) (hL : 0 < L)
    (he : ε * 2^n ≤ 2^L) (hr : 8 * (L:ℝ) * (ε * 2^n) ≤ r)
    (hs : (ε * 2^n)^2 < 2 * 2^n) (hc : r + 1 + 2*k ≤ d) (hk : 0 < k)
    (hb : 0 < B) (hB : 2^n ≤ B^(2*k)) :
    size f ≤ reconstruction n B (size g) ∧
      batchSize f ≤ reconstruction n B (batchSize g) := by
  obtain ⟨A,C,he,ha,ht⟩ := h.log_condition hL he hr hs hc
  have hh : #C ≤ B^(2*k) := (card_le_univ C).trans (by simpa [BitString] using hB)
  exact ⟨he.size_le ha ht hb hk hh,Nat.ceil_le.mpr (he.price_le ha ht hb hk hh (Nat.le_ceil _))⟩

variable {F G : Tables} {D R : ℕ → ℕ} {e : ℕ → ℝ}

def LogRoom (D R : ℕ → ℕ) (e : ℕ → ℝ) : Prop :=
  Scale (fun n => D n - (R n + 1)) ∧ ∀ᶠ n in atTop, (e n * 2^n)^2 < 2 * 2^n ∧
    ∃ L : ℕ, 0 < L ∧ e n * 2^n ≤ 2^L ∧ 8 * (L:ℝ) * (e n * 2^n) ≤ R n

theorem LogRoom.bounds (hd : LogRoom D R e)
    (h : ∀ᶠ n in atTop, EntryClose (F n) (G n) (D n) (e n)) :
    ∃ p : ℕ, ∀ᶠ n in atTop,
      size (F n) ≤ reconstruction n (n^p) (size (G n)) ∧
      batchSize (F n) ≤ reconstruction n (n^p) (batchSize (G n)) := by
  obtain ⟨p,hp⟩ := hd.1.resolves
  refine ⟨p,?_⟩
  filter_upwards [hp,h,hd.2,eventually_ge_atTop 1] with n hn hh hr h1
  obtain ⟨hs,L,hL,he,hR⟩ := hr
  have ht := hn.pos
  exact hh.log_transfer hL he hR hs (k := (D n - (R n+1))/2) (by omega) ht
    (pow_pos h1 _) ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)).trans hn)

theorem LogRoom.entries (hd : LogRoom D R e)
    (h : ∀ᶠ n in atTop, EntryClose (F n) (G n) (D n) (e n)) : Comparable F G := by
  obtain ⟨p,hp⟩ := hd.bounds h
  obtain ⟨q,hq⟩ := hd.bounds (h.mono fun _ hn => hn.symm)
  refine ⟨⟨fun hf => ?_,fun hg => ?_⟩,⟨fun hf => ?_,fun hg => ?_⟩⟩
  · exact (reconstruction_poly hf (B := fun n => n^q) (by fun_prop)).mono
      (hq.mono fun _ hn => hn.1)
  · exact (reconstruction_poly hg (B := fun n => n^p) (by fun_prop)).mono
      (hp.mono fun _ hn => hn.1)
  · exact (reconstruction_poly hf (B := fun n => n^q) (by fun_prop)).mono
      (hq.mono fun _ hn => hn.2)
  · exact (reconstruction_poly hg (B := fun n => n^p) (by fun_prop)).mono
      (hp.mono fun _ hn => hn.2)

end Noise

end QGCT.Masking
