module

public import QGCT.Gap.SparseDomain

/-!
# Transfer from a self-contained list of finite price checks

For integer b, all targets with optimal submodular price at
least b have certificates on one common list. Conversely,
any valid list proving the threshold gives b ordinary gates.
The choice of list can even depend on the proposed certificate.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Sparse

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

open Round (budget level)
open Balance (paid Tables mem_paid)
open Zone (Label)

variable {D : Set (Pool n)} {w : D → Label b k}

open Slices.Support (live)

def radius (b : ℕ) := (2*b+1)*b

def rows (n b : ℕ) := (1024*(4*radius b + 2 + n)^2)^((4*radius b+2)^2)

def Certified (b : ℕ) (T : Pool n) := ∃ (D : Set (Pool n)) (w : D → Label b (2*b)),
  Small D (radius b) ∧ Valid w ∧ Reaches w T

theorem universal (n b : ℕ) : ∃ D : Set (Pool n), Small D (radius b) ∧
    ∀ T : Pool n, (b:ℝ) ≤ maximumPrice T → ∃ w : D → Label b (2*b), Valid w ∧ Reaches w T := by
  obtain ⟨D,q,hs,hq⟩ := domain n (radius b)
  exact ⟨D,hs,fun _ ht => hq.complete ht⟩

theorem complete (ht : (b:ℝ) ≤ maximumPrice T) : Certified b T := by
  obtain ⟨D,hs,h⟩ := universal n b
  obtain ⟨w,hw,hr⟩ := h T ht
  exact ⟨D,w,hs,hw,hr⟩

theorem Certified.sound (h : Certified b T) : b ≤ poolCost T := by
  obtain ⟨D,w,_,hw,ht⟩ := h
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · exact Nat.zero_le _
  exact cost hb hw ht

theorem Certified.near (h : Certified b T) :
    (((2:ℝ)*b)/(2*b+1))^2*b ≤ maximumPrice T := by
  obtain ⟨D,w,_,hw,ht⟩ := h
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · simpa using Zone.global_nonneg T
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using price_fraction hb (by positivity) hw ht

theorem Certified.singleton (h : Certified b {f}) : b ≤ complexity interpretation (single f) :=
  h.sound.trans_eq (optimalPrice_singleton f)

theorem transfer (b : ℕ) (T : Pool n) : ((b:ℝ) ≤ maximumPrice T → Certified b T) ∧
    (Certified b T → b ≤ poolCost T) := ⟨complete,Certified.sound⟩

theorem Small.rows (h : Small D (radius b)) : Nat.card D ≤ rows n b := by
  apply h.card.trans
  have he := count_bound n (radius b)
  rw [show Zone.width (2*radius b) = 4*radius b+2 by unfold Zone.width; omega] at he
  exact he

theorem Small.entries (h : Small D t) (hs : S ∈ D) : Nat.card S < 4*t+2 := by
  have he : (↑(paid S) : Pool n) = S := h.normal S hs
  rw [← he,Nat.card_coe_set_eq,Set.ncard_coe_finset]
  exact h.few S hs

theorem Small.description (h : Small D t) (hs : S ∈ D) :
    ∃ A : Finset (Fin n), A.card ≤ 6*t ∧
      ∀ f ∈ S, ∀ x y : BitString n, (∀ i ∈ A, x i = y i) → f x = f y := by
  refine ⟨live S,h.active _ hs,fun f hf x y he => Slices.Support.agree (fun i hi => he i ?_)⟩
  have hu : f ∈ erase S := by rwa [h.normal S hs]
  exact Slices.Support.mem_live.mpr ⟨f,hu,hi⟩

theorem bound (h : Certified b T) :
    ∃ (D : Set (Pool n)) (w : D → Label b (2*b)),
      Nat.card D ≤ rows n b ∧
      (∀ S ∈ D, Nat.card S < 4*radius b+2 ∧ (live S).card ≤ 6*radius b) ∧
      (∀ S : D, (w S).val ≤ 16*b^4) ∧ Valid w ∧ Reaches w T := by
  obtain ⟨D,w,hs,hw,ht⟩ := h
  refine ⟨D,w,hs.rows,fun S he => ⟨hs.entries he,hs.active _ he⟩,fun S => ?_,hw,ht⟩
  have he : level b (2*b) = 16*b^4 := by unfold level Round.span; ring
  rw [← he]
  exact Nat.le_of_lt_succ (w S).isLt

end QGCT.Gap.Library.Sparse
