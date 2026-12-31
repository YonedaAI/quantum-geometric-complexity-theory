module

public import QGCT.Masking.QuerySignalBranchSize

/-!
# Large sets of nearby tables with identical bounded-order signed moments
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

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

def Sparse (k : ℕ) (f g : BooleanFunction n) := 2^k * Noise.edits f g ≤ 2^n

theorem Sparse.scale {u v : BooleanFunction m} (h : Sparse k f g)
    (he : Noise.edits u v ≤ 2^p * Noise.edits f g) (hfit : n+p+j ≤ m) :
    Sparse (k+j) u v := by
  unfold Sparse at *
  apply (Nat.mul_le_mul_left _ he).trans
  rw [pow_add,show 2^k*2^j*(2^p*Noise.edits f g) =
    (2^k*Noise.edits f g)*2^p*2^j by ring]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)).trans
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) hfit

theorem Sparse.pad (h : Sparse k f g) (p : ℕ) : Sparse k (pad p f) (pad p g) :=
  h.scale (j := 0) (suffix_edits ..).le le_rfl

theorem Sparse.balance (h : Sparse k f g) : Sparse k (balance f) (balance g) :=
  h.scale (p := 1) (j := 0) (balance_edits ..).le le_rfl

theorem Sparse.branch (h : Sparse k f g) (u : BooleanFunction n) (p : ℕ) :
    Sparse (k+p) (branch f u p) (branch g u p) :=
  h.scale (p := 1) (branch_edits ..).le (by omega)

theorem sparse_ball (hf : Noise.edits f (emptyTable n) ≤ 2^j)
    (hg : Noise.edits g (emptyTable n) ≤ 2^j) (hk : k+j+1 ≤ n) :
    Sparse k f g := by
  have he (u : BooleanFunction n) :
      Noise.weight u = Noise.edits u (emptyTable n) := by
    simp [Noise.weight,Noise.edits,emptyTable]
  have hh := Noise.weight_add f g
  rw [Noise.weight_combine,he,he] at hh
  apply (Nat.mul_le_mul_left _ (hh.trans (Nat.add_le_add hf hg))).trans
  rw [← two_mul,← pow_succ',← pow_add,← Nat.add_assoc]
  exact Nat.pow_le_pow_right (by decide) hk

def Cluster (n r k j : ℕ) :=
  ∃ (S : Set (BooleanFunction n)) (g : BooleanFunction n), g ∈ S ∧ Low (r+2) g ∧
    2^(2^j) ≤ S.ncard ∧ (∀ f ∈ S, EvenAgreement f g (2^r-1)) ∧
      ∀ f ∈ S, ∀ v ∈ S, Sparse k f v

theorem cluster (hk : k+j+1 ≤ m) (hfit : 2^r*m ≤ n) : Cluster n r k j := by
  let t := 2^r-1
  have ht : t+1 = 2^r := Nat.sub_add_cancel (show 0 < 2^r by positivity)
  have hh : t*m+m ≤ n := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,ht];exact hfit
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hh
  let _ : NeZero m := ⟨by omega⟩
  let b := wordBasis m
  let J := pad p ∘ oddMasked b 0 t
  let S := {f : BooleanFunction m | Noise.edits f (emptyTable m) ≤ 2^j}
  have hi : Function.Injective J := (pad_injective ..).comp (oddMasked_injective ..)
  refine ⟨J '' S,pad p (oddBit b 0 t),?_,(Noise.oddBit_degree b 0
    (show t<2^r by omega)).pad p,?_,?_,?_⟩
  · exact ⟨emptyTable m,by simp [S,Noise.edits],congrArg (pad p) (oddMasked_false b 0 t)⟩
  · rw [Set.ncard_image_of_injective _ hi]
    exact Noise.edits_card _ (Nat.pow_le_pow_right (by decide) (by omega))
  · rintro _ ⟨f,hf,rfl⟩
    exact (show EvenAgreement (oddMasked b 0 t f) (oddBit b 0 t) t from
      odd_even_moment b 0 f).pad p
  rintro _ ⟨f,hf,rfl⟩ _ ⟨v,hv,rfl⟩
  exact ((sparse_ball hf hv hk).scale (j := 0) (mask_edits b 0 t f v).le (by omega)).pad p

end Coherent.Quotients.Fusion

end QGCT.Masking
