module

public import QGCT.Masking.QuerySparseCoefficients

/-!
# A common finite certificate for powered moments and supported probes

For each error model, a failure of reconstruction would yield a
low-energy derivative. Amplifying the derivative through r disjoint
slices gives incompatible bounds on the same projected family.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments
open Noise (combine emptyTable)
open scoped Classical

namespace Coherent.Sparsify

open Cycles (row energy observed)
open Free (probes)
open Coherent.Dense.Quadratic (Sparse)

variable {n m l c k t s q D B : ℕ} {f g u : BooleanFunction n}
    {z : Fin m → BitString n} {δ ε : ℝ}

variable {r : ℕ}

def cost (n : ℕ) := 2^(8+2*n)

def tolerance (n : ℕ) : ℝ := 1 / (16*2^n)

theorem tol_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity

theorem tol_bound (n : ℕ) : tolerance n * 2^n ≤ 1/16 := by
  unfold tolerance
  field_simp
  exact le_rfl

theorem normalized (n : ℕ) : (cost n:ℝ)*tolerance n^2 = 1 := by
  have hh : (cost n:ℝ) = (16*2^n)^2 := by
    rw [cost,Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_comm 2 n,pow_mul]
    ring
  rw [hh,← mul_pow,tolerance,mul_one_div,div_self (by positivity),one_pow]

def Protected (f g : BooleanFunction n) (l k : ℕ) :=
  ∀ (a : Fin 2 → BitString n) {m : ℕ} [NeZero m] (z : Fin m → BitString n),
    tolerance n^2*(m:ℝ)^(2*k) < energy (l+1+(l+1)) k (row f 2 a) z g

theorem protected_of_close (h : Cycles.Close f g (l+1) (2*t) ε)
    (ht : r*k ≤ t) (hw : r ≤ 2^n) (he : 0 ≤ ε) (hp : (8*ε)^2 < r*((2:ℝ)^n)^l) :
    Protected f g l k := by
  intro a m hm z
  by_contra! hh
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card (BitString n) by simpa using hw)
  obtain ⟨P,y,hP,hf,hg⟩ := one_slice f a (tol_pos n) hh
  obtain ⟨Q,hQ,hu,hv⟩ := many_slices x P hf hg
  obtain ⟨E,hS,hE,hc⟩ := pooled_frame Q x le_rfl hu hv (tol_bound n)
  have hq : Q.k ≤ t := by rwa [hQ,hP]
  have hl := hc.trans (E.parity_bound Q.Z hS hE he (h.lower hq))
  let R := (r:ℝ)*((2:ℝ)^n)^l
  have hR : 0 < R := (sq_nonneg _).trans_lt hp
  have h₁ : 8*ε < Real.sqrt R := (Real.lt_sqrt (by positivity)).mpr hp
  have h₂ := mul_lt_mul_of_pos_left h₁ (Real.sqrt_pos.mpr hR)
  rw [← sq,Real.sq_sqrt hR.le] at h₂
  change R/8 ≤ Real.sqrt R * ε at hl
  linarith only [hl,h₂]

theorem Agrees.protected (h : Agrees f g (l+1) t (q+4) ε)
    (ht : r*k ≤ t) (hw : r ≤ 2^n) (hs : 0 < s) (hr : s ≤ r*(2^n)^l) (hq : s ≤ 2^q)
    (hp : (16384 * 2^n * ε)^2 * ((2:ℝ)^n)^l < s*(r:ℝ)) :
    Protected f g l k := by
  intro a m hm z
  by_contra! hh
  obtain ⟨F,hF,hb⟩ := amplified f a (tol_pos n) (tol_bound n) ht hw hh hs hr hq
  have he := hb.trans (mul_le_mul_of_nonneg_left (h F hF) (by positivity))
  have hl := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
  rw [Real.sq_sqrt (by positivity),div_le_iff₀ (by positivity)] at hl
  exact hp.not_ge hl

theorem Protected.blocks (h : Protected f g l k) (hk : 0 < k)
    {F : Finset (BooleanFunction n)} (hg : g ∈ F) :
    ¬ Cycles.WinsFor F f 2 (l+1+(l+1)) k (cost n) m := by
  rintro ⟨a,z,hz⟩
  have he := hz g hg
  have hu := Cycles.energy_nonneg (c := l+1+(l+1)) (k := k) (row f 2 a) z g
  have hm : NeZero m := ⟨fun h => by
    rw [show (m:ℝ) = 0 by exact_mod_cast h,zero_pow (by positivity)] at he
    exact he.not_ge (mul_nonneg (Nat.cast_nonneg _) hu)⟩
  have hh := mul_le_mul_of_nonneg_left he.le (sq_nonneg (tolerance n))
  rw [← mul_assoc,mul_comm _ (cost n:ℝ),normalized,one_mul] at hh
  exact (h a z).not_ge hh

theorem Protected.finite (h : Protected f g l k) (hk : 0 < k) (hB : 0 < B)
    (ha : cost n * 2^(n*(l+1+(l+1))) ≤ B^(2*k)) :
    size f ≤ Cycles.paid n (l+1+(l+1)) B (size g) ∧
      batchSize f ≤ Cycles.paid n (l+1+(l+1)) B (batchSize g) := by
  have hp : 0 < cost n := by unfold cost; positivity
  constructor
  · exact le_of_not_gt fun hh => h.blocks hk ((Table.in_circuits g).mpr le_rfl)
      (Cycles.gate_for hB (by decide) hk hp ha hh)
  exact le_of_not_gt fun hh => h.blocks hk ((Table.in_prices g).mpr (Nat.le_ceil _))
    (Cycles.price_for hB (by decide) hk hp ha hh)

theorem room (hr : QGCT.Moments.Resolves n B k) (l : ℕ) :
    cost n * 2^(n*(l+1+(l+1))) ≤ (B^(l+1+(l+1)+8))^(2*k) := by
  rw [cost,← pow_add,← pow_mul B,mul_comm (l+1+(l+1)+8),pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left hr _)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem Protected.bounds (h : Protected f g l k)
    (hB : 0 < B) (hr : QGCT.Moments.Resolves n B k) :
    size f ≤ Cycles.paid n (l+1+(l+1)) (B^(l+1+(l+1)+8)) (size g) ∧
      batchSize f ≤ Cycles.paid n (l+1+(l+1)) (B^(l+1+(l+1)+8)) (batchSize g) :=
  h.finite hr.pos (pow_pos hB _) (room hr l)

end Coherent.Sparsify

end QGCT.Masking
