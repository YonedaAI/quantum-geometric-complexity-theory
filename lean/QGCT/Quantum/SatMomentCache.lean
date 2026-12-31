module

public import QGCT.Quantum.SatMomentLayout

/-!
# Controlling three price components on the same gates
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatMoment

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched SatBlock SatConditional
open scoped Classical BigOperators

variable {n L b c d g h i j k l m p q r s t u w z D H M N R : ℕ}
    {e : BitString n → BitString L} {a : Fin n → Fin L}
    {C : Circuit signature L 1} {P : Finset (Pins C)} {η : ℕ → ℕ}

variable {X Y Z : ℕ}

lemma exists_root (m : ℕ) : ∃ q : ℕ, m^2 ≤ q^3 :=
  ⟨m^2,Nat.le_self_pow (by decide) _⟩

/-- The least integer above the two-thirds power. -/
def magnitude (m : ℕ) := Nat.find (exists_root m)

lemma magnitude_spec (m : ℕ) : m^2 ≤ (magnitude m)^3 :=
  Nat.find_spec (exists_root m)

lemma magnitude_le (h : m^2 ≤ p^3) : magnitude m ≤ p :=
  Nat.find_min' (exists_root m) h

lemma clip_le (h : N ≤ b^3) (m : ℕ) : min N m ≤ b * magnitude m := by
  have ht : (min N m)^3 ≤ (b * magnitude m)^3 := by
    rw [pow_succ' (min N m) 2,mul_pow]
    exact Nat.mul_le_mul ((min_le_left _ _).trans h)
      ((Nat.pow_le_pow_left (min_le_right _ _) 2).trans (magnitude_spec _))
  by_contra! hh
  exact (not_lt_of_ge ht) (Nat.pow_lt_pow_left hh (by decide))

lemma dyadic_eight (k : ℕ) : Dyadic (8^k) :=
  ⟨3*k,by rw [pow_mul]; rfl⟩

lemma octave_price (hb : b ≤ 8^k) (hA : Fits A b) :
    magnitude (minimum (parityOn A)) ≤ 16^k := by
  have hh : minimum (parityOn A) ≤ (8^k)^2 := by
    obtain ⟨l,he⟩ := dyadic_eight k
    rw [he]
    exact minimum_le ⟨hA.1,hA.2.trans (hb.trans_eq he)⟩
  refine magnitude_le ((Nat.pow_le_pow_left hh 2).trans_eq ?_)
  rw [← pow_mul,← pow_mul,mul_comm k,pow_mul,← pow_mul (16:ℕ),mul_comm k,pow_mul,pow_mul (16:ℕ)]
  rfl

def tariff (X Y Z m : ℕ) := X + Y*magnitude m + Z*m

lemma square_eight (k : ℕ) : (8^k)^2 = (64:ℕ)^k := by
  rw [← pow_mul,mul_comm k,pow_mul]
  rfl

lemma tariff_le (h : ∀ m, η m ≤ tariff X Y Z m)
    {A : Finset (Fin n)} (hA : Fits A b) (hb : b ≤ 8^k) :
    η (minimum (parityOn A)) ≤ X + Y*16^k + Z*64^k := by
  have hh : minimum (parityOn A) ≤ 64^k := by
    rw [← square_eight]
    obtain ⟨i,hi⟩ := dyadic_eight k
    rw [hi]
    exact minimum_le ⟨hA.1,hA.2.trans (hb.trans_eq hi)⟩
  exact (h _).trans (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (octave_price hb hA)) _)
    (Nat.mul_le_mul_left _ hh))

lemma private_base (e : BitString n → BitString L) (h : ∀ m, η m ≤ tariff X Y Z m) (u : ℕ) :
    Cached e η (8^u) (2*(8^u)^2) (X + Y*16^u + Z*64^u) := by
  intro a c S A hS hR hA
  have hp := tariff_le h hA le_rfl
  obtain ⟨k,hk⟩ := dyadic_eight u
  rw [hk] at hA ⊢
  have hh : Fits A (2^k*1) := by simpa using hA
  obtain ⟨T,hT,ht⟩ := (SatBlock.singleton e η).emit hS hR hh
  have hv := ht.publish hp
  exact ⟨_,hT.trans (Set.subset_insert _ _),Set.mem_insert _ _,by simpa using hv⟩

lemma expand (h : ∀ m, η m ≤ tariff X Y Z m)
    (hb : b = 8^k) (hc : Cached e η b g p) :
    Cached e η (8*b) (8*g+28) (8*p + 7*(X + Y*16^(k+1) + Z*64^(k+1))) := by
  subst b
  have hd := hc.double (fun _ ht => tariff_le h ht
    (by rw [pow_succ' 8 k];omega : 2*8^k ≤ 8^(k+1)))
  have hh := hd.double (fun _ ht => tariff_le h ht
    (by rw [pow_succ' 8 k];omega : 2*(2*8^k) ≤ 8^(k+1)))
  have ht := hh.double (fun _ ht => tariff_le h ht
    (by rw [pow_succ' 8 k];omega : 2*(2*(2*8^k)) ≤ 8^(k+1)))
  rw [show 8*8^k = 2*(2*(2*8^k)) by ring]
  exact ht.weaken (by omega) (le_of_eq (by ring))

lemma weighted_cache (e : BitString n → BitString L)
    (h : ∀ m, η m ≤ tariff X Y Z m) (u l : ℕ) :
    Cached e η (8^l*8^u) (2*8^l*(8^u)^2 + 4*(8^l-1))
      ((2*8^l-1)*X + 14*Y*16^(u+l) + 8*Z*64^(u+l)) := by
  induction l with
  | zero =>
    rw [pow_zero,one_mul]
    refine (private_base e h u).weaken ?_ ?_
    · norm_num
    norm_num
    linarith only [Nat.zero_le (Y*16^u),Nat.zero_le (Z*64^u)]
  | succ l ih =>
    have hd := expand h (show 8^l*8^u = 8^(u+l) by rw [pow_add,mul_comm]) ih
    rw [pow_succ' 8 l,mul_assoc 8 (8^l)]
    refine hd.weaken ?_ ?_
    · have hh : 1 ≤ 8^l := one_le_pow₀ (by norm_num)
      rw [show 8*8^l-1 = 8*(8^l-1)+7 by omega]
      exact le_of_eq (by ring)
    rw [← Nat.add_assoc u l 1,pow_succ' 16 (u+l),pow_succ' 64 (u+l)]
    have hs : 1 ≤ 8^l := one_le_pow₀ (by norm_num)
    have ht : 8*(2*8^l-1)+7 = 2*(8*8^l)-1 := by omega
    rw [← ht]
    exact le_of_eq (by ring)

def joint (u l : ℕ) : ℕ → ℕ :=
  tariff ((8^l*8^u)^2) (8^l*4^(u+l)) (8^l)

def cachePrice (u l : ℕ) := 24*8^l*(8^l*8^u)^2

lemma width_power (u l : ℕ) : 8^l*8^u = (8:ℕ)^(u+l) := by
  rw [pow_add,mul_comm]

lemma joint_cache (e : BitString n → BitString L)
    (ht : ∀ m, η m ≤ joint u l m) (hw : 8^u ≤ r) :
    Cached e η (8^l*8^u) (6*r*(8^l*8^u)) (cachePrice u l) := by
  unfold joint at ht
  refine (weighted_cache e ht u l).weaken ?_ ?_
  · have hs := (one_le_pow₀ (by decide : 1 ≤ 8) (n:=u))
    have hv := Nat.le_mul_of_pos_right r hs
    have h₁ : 1 ≤ r := hs.trans hw
    have h₂ := Nat.le_mul_of_pos_left (8^l) (h₁.trans hv)
    linarith only [Nat.mul_le_mul_left (8^l*8^u) hw,
      h₂,Nat.sub_le (8^l) 1]
  unfold cachePrice
  have hv : (8^l*8^u)^2 = (64:ℕ)^(u+l) := by rw [width_power,square_eight]
  have hz : 4^(u+l)*16^(u+l) = (64:ℕ)^(u+l) := by rw [← mul_pow];rfl
  rw [hv]
  linarith only [Nat.mul_le_mul_right (64^(u+l)) (Nat.sub_le (2*8^l) 1),
    congrArg (fun z => 8^l*z) hz]



end QGCT.Quantum.SatMoment
