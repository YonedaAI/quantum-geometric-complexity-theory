module

public import QGCT.Gap.SparseArity

/-!
# Threshold witnesses at bounded arity

A large paid set or a large coverage set already proves the
bound. In all other cases the price and every batch cost are
preserved by a projection to 2 b inputs. A singleton needs only
b inputs. The remaining price table size depends solely on b.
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

open Slices.Support (live support covered)
open Voting (coordinates)

variable {m : ℕ}

def image (σ : Fin n → Fin m) (S : Pool n) : Pool m :=
  (fun f => f ∘ (fun x => x ∘ σ)) '' S

theorem image_le (σ : Fin n → Fin m) (S : Pool n) : maximumPrice (image σ S) ≤ maximumPrice S := by
  let φ : BitString m → BitString n := fun x => x ∘ σ
  have he : coordinates φ ⊆ inputs m := by
    rintro _ ⟨i,rfl⟩
    exact ⟨σ i,rfl⟩
  have hc := (Zone.maximum_le_cost (coordinates φ)).trans (Nat.cast_le.mpr
    (show poolCost (coordinates φ) ≤ 0 from
      ((optimalPrice m).mono he).trans (optimalPrice m).free.le))
  apply (Voting.maximum_substitution φ S).trans
  simpa using add_le_add_left hc (maximumPrice S)

@[simp] theorem image_id (S : Pool n) : image id S = S := by
  change id '' S = S
  exact Set.image_id S

theorem count_lower (S : Pool n) : ((paid S).card:ℝ) ≤ maximumPrice S := by
  simpa [Slices.Lift.countPrice] using
    price_le_maximum (Slices.Lift.countPrice n) Nat.one_pos S

theorem cover_lower (S : Pool n) : ((covered S).card:ℝ) ≤ maximumPrice S := by
  simpa [Slices.Support.price] using
    price_le_maximum (Slices.Support.price n) Nat.one_pos S

def Minor (S : Pool n) (b m : ℕ) := ∃ a ≤ m, ∃ σ : Fin n → Fin a, Certified b (image σ S)

theorem minor (hb : 0 < m) (hl : (live S).card ≤ m) (hs : (b:ℝ) ≤ maximumPrice S) :
    Minor S b m := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact ⟨0,Nat.zero_le _,id,by rw [image_id]; exact complete hs⟩
  refine ⟨m,le_rfl,index S hb hl,complete ?_⟩
  change (b:ℝ) ≤ maximumPrice (shrink S hb hl)
  rwa [price_eq S hn hb hl]

def fraction (b : ℕ) : ℝ := (((2:ℝ)*b)/(2*b+1))^2*b

theorem fraction_le (b : ℕ) : fraction b ≤ b :=
  mul_le_of_le_one_left (Nat.cast_nonneg _)
    (pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith)))

theorem fraction_gt (b : ℕ) : (b:ℝ)-1 < fraction b := by
  unfold fraction
  rw [div_pow,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  linarith only [Nat.cast_nonneg b (α:=ℝ)]

theorem Minor.price (h : Minor S b m) : fraction b ≤ maximumPrice S := by
  obtain ⟨a,_,σ,ht⟩ := h
  exact ht.near.trans (image_le σ S)

theorem integer (h : fraction b ≤ maximumPrice S) : b ≤ poolCost S := by
  have hh := (fraction_gt b).trans_le (h.trans (Zone.maximum_le_cost S))
  have hm : (b:ℝ) < poolCost S + (1:ℝ) := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hm)

def PoolWitness (b : ℕ) (S : Pool n) :=
  b ≤ (paid S).card ∨ b ≤ (covered S).card ∨ Minor S b (2*b)

theorem pool_complete (h : (b:ℝ) ≤ maximumPrice S) : PoolWitness b S := by
  by_cases hp : b ≤ (paid S).card
  · exact .inl hp
  by_cases hc : b ≤ (covered S).card
  · exact .inr (.inl hc)
  have hl := Slices.Support.live_le S
  exact .inr (.inr (minor (by omega) (by omega) h))

theorem PoolWitness.price (h : PoolWitness b S) : fraction b ≤ maximumPrice S := by
  rcases h with hp|hc|hm
  · exact (fraction_le b).trans ((Nat.cast_le.mpr hp).trans (count_lower S))
  · exact (fraction_le b).trans ((Nat.cast_le.mpr hc).trans (cover_lower S))
  exact hm.price

theorem PoolWitness.sound (h : PoolWitness b S) : b ≤ poolCost S := integer h.price

def Witness (b : ℕ) (f : BooleanFunction n) := b = 0 ∨ b < (support f).card ∨ Minor {f} b b

theorem witness_complete (h : (b:ℝ) ≤ maximumPrice {f}) : Witness b f := by
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · exact .inl rfl
  by_cases hc : b < (support f).card
  · exact .inr (.inl hc)
  exact .inr (.inr (minor hb ((live_single f).trans (le_of_not_gt hc)) h))

theorem Witness.price (h : Witness b f) : fraction b ≤ maximumPrice {f} := by
  rcases h with rfl|hs|hm
  · exact (fraction_le 0).trans (by simpa using Zone.global_nonneg {f})
  · have he := Slices.Support.support_le (Set.mem_singleton f)
    exact (fraction_le b).trans ((Nat.cast_le.mpr (show b ≤ (covered {f}).card by omega)).trans
      (cover_lower {f}))
  exact hm.price

theorem Witness.sound (h : Witness b f) : b ≤ complexity interpretation (single f) :=
  (integer h.price).trans_eq (optimalPrice_singleton f)

theorem singleton_transfer (b : ℕ) (f : BooleanFunction n) :
    ((b:ℝ) ≤ maximumPrice {f} → Witness b f) ∧
    (Witness b f → b ≤ complexity interpretation (single f)) :=
  ⟨witness_complete,Witness.sound⟩

end QGCT.Gap.Library.Sparse
