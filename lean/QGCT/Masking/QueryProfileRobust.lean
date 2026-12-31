module

public import QGCT.Masking.QueryProfileEntropy

/-!
# Many pairwise compatible tables far from low-cost tables

The count excludes entire Hamming balls around both low-cost classes,
including arbitrary translated and complemented variants. The same edit
radius also serves as the simultaneous lower bound on both resources.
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

open Noise
open QGCT.Batch (maximumPrice)

def overhead (n x : ℕ) :=
  let d := n+x+1
  d+(3+d*2)*x+d+289*d^3

def radiusCost (n x : ℕ) := n+1+(overhead n x+1)+(n+1)*x

def exceptional (n x : ℕ) := {f : BooleanFunction n | ¬ HardBall f x x x}

theorem overhead_bounds (n x : ℕ) :
    circuitBits n x ≤ overhead n x ∧ classExponent n x ≤ overhead n x := by
  have hu : Nat.clog 2 (n+x+1) ≤ n+x+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold overhead
  refine ⟨le_trans ?_ (Nat.le_add_right ..),(classExponent_le ..).trans (Nat.le_add_left ..)⟩
  unfold circuitBits
  dsimp only
  gcongr

theorem exceptional_bound (n x : ℕ) :
    (exceptional n x).ncard ≤ 2^radiusCost n x := by
  have hd : Fintype.card (BitString n × Bool) ≤ 2^(n+1) := by
    rw [Fintype.card_prod,rows,Fintype.card_bool,pow_succ]
  let v := fun (j : BitString n × Bool) h => Variant h j.1 j.2
  obtain ⟨hc,hp⟩ := overhead_bounds n x
  apply le_trans _ (buffer_card (r := x) _ v (both_count hc hp) hd)
  apply Set.ncard_mono
  intro f hf
  by_contra hx
  apply hf
  intro a b y hy
  rw [variant_edits] at hy
  have hh : y ∉ {w : BooleanFunction n | Moments.Small x w} ∪ {w | Cheap x w} := by
    intro hw
    exact hx (Dense.contained _ v (j := (a,b)) hw hy)
  exact ⟨lt_of_not_ge (fun h => hh (Or.inl h)),lt_of_not_ge (fun h => hh (Or.inr h))⟩

theorem many_hard {X : Set (BooleanFunction n)} (h : 2^l ≤ X.ncard)
    (hc : radiusCost n x < l) : 2^(l-1) ≤ {f ∈ X | HardBall f x x x}.ncard := by
  have he : X ⊆ {f ∈ X | HardBall f x x x} ∪ exceptional n x := by
    intro f hf
    by_cases hu : HardBall f x x x
    · exact Or.inl ⟨hf,hu⟩
    exact Or.inr hu
  have hu := ((h.trans (Set.ncard_mono he)).trans (Set.ncard_union_le ..)).trans
    (Nat.add_le_add_left ((exceptional_bound n x).trans (Nat.pow_le_pow_right
      (by decide : 0 < 2) (by omega : radiusCost n x ≤ l-1))) _)
  rw [show 2^l = 2^(l-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ l)]] at hu
  omega

def Gap (M : Magnitude.Tests) (n m r s x l : ℕ) :=
  ∃ (X : Set (BooleanFunction n)) (g : BooleanFunction n), g ∈ X ∧ size g ≤ s ∧
    Tree m r g ∧ (∀ f ∈ X, ∀ v ∈ X, M n f v) ∧
      2^l ≤ {f ∈ X | HardBall f x x x}.ncard

theorem Mass.gaps (h : Mass α M D) (r : ℕ) :
    ∃ B, PolynomiallyBounded B ∧ ∀ᶠ n in atTop, ∀ x, radiusCost n x < D n →
      Gap M n (width α n) r (B n) x (D n - 1) := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with n hn
  obtain ⟨X,g,hg,hc,ht,hl,hm⟩ := hn
  exact fun _ hx => ⟨X,g,hg,hc,ht r,hm,many_hard hl hx⟩

theorem hard_self (h : HardBall f x x x) :
    x < size f ∧ (x:ℝ) < maximumPrice {f} := by
  apply h (origin n) false f
  simp [Variant,Noise.edits]

end Coherent.Quotients.Fusion

end QGCT.Masking
