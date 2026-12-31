module

public import QGCT.Masking.QueryLeadingIsolation

/-!
# Separating the leading term of sparse synthesis

The occupied buckets require one sparse indicator. The exceptional
support requires very few explicit minterms. Every other polynomial
overhead is absorbed by the spare address bits.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Leading

open Interpolation (Dense)

variable {n u p w k m h l z A : ℕ}

def overhead (n u l : ℕ) :=
  u*((n+2)^2*(64*(n+1)^2)) +
  u*n*(n*(24*n) + 2*(n*(6*(n+1)+4)) + (n*6+2) + 2) +
  u*n*(2*n+2)*2^(2*l)

theorem occupancy (hA : Dense A) (hk : l ≤ h) (hh : h ≤ p)
    (ha : u*64*(h+1)*A*2^l ≤ p) (hn : p+h ≤ n)
    (ho : overhead n u l ≤ 2^h) (T : Finset (BitString (p+h))) (ht : #T ≤ 2^(p+l)) :
    u*p*size (Entropy.table T) ≤ p*2^p+2^p := by
  have hb := Entropy.entropy hA (show p+l ≤ p+h by omega) T ht
  have hv : u*((p+l+2)^2*(64*(p+h+1)^2)) ≤ 2^p := by
    apply le_trans _ (ho.trans (Nat.pow_le_pow_right (by decide) hh))
    unfold overhead
    apply le_add_right
    apply le_add_right
    gcongr; omega
  have hu := Nat.mul_le_mul_right (2^p) ha
  have he : u * (64*(p+h+1-(p+l))*A*2^(p+l)) ≤ p*2^p := by
    rw [pow_add]
    apply le_trans _ hu
    calc
      _ ≤ u * (64*(h+1)*A*(2^p*2^l)) := by gcongr; omega
      _ = _ := by ring
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left u (show p ≤ p+l+2 by omega))).trans
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ hb).trans (by rw [Entropy.cost,mul_add]; exact Nat.add_le_add he hv)

theorem exceptions (hw : w ≤ 2^(p+l)) (hz : 2^(p+h)*z ≤ w*w)
    (hn : p ≤ n) (ho : overhead n u l ≤ 2^h) :
    u*p*(z*(2*n+2)) ≤ 2^p := by
  have hh : u*p*(2*n+2)*2^(2*l) ≤ 2^h := by
    apply le_trans _ ho
    unfold overhead
    apply le_add_left
    gcongr
  have hm : 2^h*z ≤ 2^(2*l)*2^p := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^p)
    rw [← mul_assoc,← pow_add]
    apply (hz.trans (Nat.mul_le_mul hw hw)).trans_eq
    simp only [← pow_add]
    congr 1
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^h)
  linarith only [Nat.mul_le_mul_left (u*p*(2*n+2)) hm,Nat.mul_le_mul_right (2^p) hh]

theorem fixed_cost (hp : p ≤ k) (ho : overhead (k+m) u l ≤ 2^h) (hh : h ≤ p) :
    u*p*(m*(24*k) + 2*(k*(6*(m+1)+4)) + (m*6+2) + 2) ≤ 2^p := by
  apply le_trans _ (ho.trans (Nat.pow_le_pow_right (by decide) hh))
  unfold overhead
  apply le_add_right
  apply le_add_left
  gcongr <;> omega

theorem sparse (hA : Dense A) (hI : Interpolates u p w) (hw : w ≤ 2^(p+l))
    (hk : l ≤ h) (hh : h ≤ p) (hp : 1 ≤ p)
    (ha : u*64*(h+1)*A*2^l ≤ p) (ho : overhead (p+h+m) u l ≤ 2^h)
    (S : Finset (BitString (p+h+m))) (hs : #S ≤ w) :
    u*p*size (Entropy.table S) ≤ m*((u+2)*w)+4*p*2^p := by
  have hi : w ≤ 2^(p+h) := hw.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨T,ht,z,hz,he⟩ := cost hI hi S hs
  have h₁ := occupancy hA hk hh ha (Nat.le_add_right ..) ho T (ht.trans hw)
  have h₂ := exceptions hw hz (by omega : p ≤ p+h+m) ho
  have h₃ := fixed_cost (by omega : p ≤ p+h) ho hh
  linarith only [h₁,h₂,h₃,he,Nat.mul_le_mul_right (2^p) hp]

end Coherent.Leading

end QGCT.Masking
