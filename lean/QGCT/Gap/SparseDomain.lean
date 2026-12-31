module

public import QGCT.Gap.SparseCombination
public import QGCT.Gap.SupportTrim

/-!
# A common list of small states using few coordinates

The repaired code bounds the number of possible paid sets.
A second price bounds the union of their essential coordinates.
Each listed state can therefore be stored using truth tables
on a smaller domain, even when the ambient arity is large.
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

open LinearRank (Rank)
open Slices.Support (live covered)
open Zone (width digit)

def count (n t : ℕ) := 2^(digit n (2*t) * (width (2*t))^2)

theorem count_bound (n t : ℕ) :
    count n t ≤ (1024*(width (2*t)+n)^2)^((width (2*t))^2) := by
  unfold count digit
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_add,pow_mul,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.pow_log_le_self 2 (by unfold width; positivity)) 2)

theorem count_by_paid {v : Tables n → ℕ} (hf : (univ.filter fun S => v S < s).card ≤ 2^s)
    (h : ∀ S ∈ D, erase S = S ∧ v (paid S) < s) : Nat.card D ≤ 2^s := by
  let G := {S : Tables n // v S < s}
  let F : D → G := fun S => ⟨paid S.val,(h S.val S.property).2⟩
  have hi : Function.Injective F := by
    intro S T he
    have hh : paid S.val = paid T.val := congrArg Subtype.val he
    apply Subtype.ext
    rw [← (h S.val S.property).1,← (h T.val T.property).1]
    exact congrArg (fun A : Tables n => (A : Pool n)) hh
  refine (Nat.card_le_card_of_injective _ hi).trans ?_
  unfold G
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact hf

structure Small (D : Set (Pool n)) (t : ℕ) : Prop where
  card : Nat.card D ≤ count n t
  normal : ∀ S ∈ D, erase S = S
  few : ∀ S ∈ D, (paid S).card < 4*t+2
  active : ∀ S ∈ D, (live S).card ≤ 6*t

theorem average_cover {Q : SubmodPrice n b} (hb : 0 < b)
    (he : 2*t*b ≤ Q.value S ∨ 2*t ≤ (covered S).card) :
    (t:ℝ) ≤ (blend (normalizedRank Q) (normalizedRank (Slices.Support.price n)) 1).value S := by
  simp only [blend,normalizedRank,Slices.Support.price,Nat.cast_one,one_mul,div_one]
  rw [le_div_iff₀ (by norm_num)]
  rcases he with he|he
  · have hm : (t:ℝ)*(1+1)*b ≤ Q.value S := by
      have hh : t*(1+1)*b ≤ Q.value S := by rwa [show t*(1+1)*b = 2*t*b by ring]
      exact_mod_cast hh
    exact ((le_div_iff₀ (Nat.cast_pos.mpr hb)).mpr hm).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hm : (t:ℝ)*(1+1) ≤ (covered S).card := by
    have hh : t*(1+1) ≤ (covered S).card := by omega
    exact_mod_cast hh
  exact hm.trans (le_add_of_nonneg_left (by positivity))

theorem domain (n t : ℕ) : ∃ (D : Set (Pool n)) (q : Rank (BooleanFunction n)),
    Small D t ∧ Protects D q t := by
  obtain ⟨k,hk⟩ := Zone.code_exists n (2*t)
  let B := digit n (2*t)*(2*width (2*t)+1)
  let P := hk.price
  let R := Slices.Support.price n
  let v := Balance.repair (width (2*t)) (digit n (2*t)) k
  let D := {S : Pool n | erase S = S ∧ P.value S < 2*t*B ∧ (covered S).card < 2*t}
  have hb : 0 < B := by unfold B digit; positivity
  have low (S : Pool n) (hs : S ∈ D) : v (paid S) < digit n (2*t)*(width (2*t))^2 := by
    have he : v (paid S) - v ∅ < 2*t*B := hs.2.1
    have h₀ : v ∅ ≤ 3 := hk.base
    have hr : 2*t*B+3 ≤ digit n (2*t)*(width (2*t))^2 := Zone.room n (2*t)
    omega
  have few (S : Pool n) (hs : S ∈ D) : (paid S).card < 4*t+2 := by
    by_contra! he
    exact (low S hs).ne (Balance.saturated (by unfold width; omega))
  have small : Small D t := by
    refine ⟨count_by_paid (hk.few _ le_rfl) (fun S hs => ⟨hs.1,low S hs⟩),
      fun _ hs => hs.1,few,fun S hs => ?_⟩
    have h₁ := few S hs
    have h₂ : (covered S).card < 2*t := hs.2.2
    have h₃ := Slices.Support.live_le S
    omega
  refine ⟨D,blend (normalizedRank P) (normalizedRank R) 1,small,
    blend_free (normalized_free P) (normalized_free R) 1,
    blend_gate (normalized_gate P hb) (normalized_gate R Nat.one_pos) 1,?_⟩
  intro S hs
  apply average_cover (Q:=P) hb
  by_contra! he
  exact hs ⟨erase_idem S,(erase_eq P S).trans_lt he.1,
    (show R.value (erase S) < 2*t from (erase_eq R S).trans_lt he.2)⟩

end QGCT.Gap.Library.Sparse
