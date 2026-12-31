module

public import QGCT.Quantum.SatMomentLevels

/-!
# A normalized peak in a finite window of clipping levels
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatMoment

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched SatConditional SatTrail SatContrast
open scoped Classical BigOperators

variable {n L d a b i j k m s t M : ℕ} {C : Circuit signature L 1}
    {e : BitString n → BitString L} {P : Finset (Pins C)}

lemma pick (hj : 64^j ≤ m) (hk : j ≤ k) :
    ∃ i ∈ Icc j k, 64^i ≤ m ∧ (i = k ∨ m < 64^(i+1)) := by
  let S := (Icc j k).filter fun i => 64^i ≤ m
  have hn : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hk⟩,hj⟩⟩
  let i := S.max' hn
  obtain ⟨hi,hv⟩ := mem_filter.mp (S.max'_mem hn)
  refine ⟨i,hi,hv,?_⟩
  have ht : j ≤ i ∧ i ≤ k := mem_Icc.mp hi
  by_cases h : i = k
  · exact Or.inl h
  refine Or.inr (lt_of_not_ge fun hu => ?_)
  exact (Nat.not_succ_le_self i) (S.le_max' (i+1) (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hu⟩))

lemma weight_eq (hi : i ≤ k) :
    8^(k-i)*64^i = 8^k * (8:ℕ)^i := by
  rw [show 64 = (8:ℕ)^2 by norm_num,← pow_mul,← pow_add,← pow_add]
  congr 1
  omega

lemma capture (hk : j ≤ k) (ha : a*64^j ≤ 32*8^k) (m : ℕ) :
    8^k * fee a (64^j) m ≤ 32 * ∑ i ∈ Icc j k, 8^(k-i) * min (64^i) m := by
  by_cases hj : 64^j < m
  · obtain ⟨i,hi,h₁,h₂⟩ := pick hj.le hk
    have hx : fee a (64^j) m ≤ 32*8^i := by
      rcases h₂ with rfl|h
      · exact (fee_le _ _ _).trans ha
      have h₂ : Nat.sqrt m < 8^(i+1) := by
        rw [Nat.sqrt_lt',← pow_mul,mul_comm, pow_mul]
        exact h
      rw [pow_succ 8 i] at h₂
      exact (fee_root _ _ _).trans (by omega)
    have hv := single_le_sum (s:=Icc j k)
      (f:=fun i => 8^(k-i) * min (64^i) m) (fun i _ => Nat.zero_le _) hi
    rw [min_eq_left h₁,weight_eq (mem_Icc.mp hi).2] at hv
    linarith only [hv,Nat.mul_le_mul_left (8^k) hx]
  rw [fee,ite_eq_right hj,mul_zero]
  exact Nat.zero_le _

lemma weighted_bound (hk : j ≤ k) (ha : a*64^j ≤ 32*8^k)
    (C : Circuit signature L 1) (e : BitString n → BitString L) (P : Finset (Pins C)) :
    8^k * (∑ w ∈ signals C \ P, fee a (64^j) (least C e w univ)) ≤
      32 * ∑ i ∈ Icc j k, 8^(k-i) * SatBand.clippedCost C e (64^i) P := by
  rw [mul_sum]
  refine (sum_le_sum fun w _ => capture hk ha (least C e w univ)).trans_eq ?_
  rw [← mul_sum,sum_comm]
  simp only [SatBand.clippedCost,mul_sum]


lemma geometric (k : ℕ) : (∑ i ∈ range k, (2:ℕ)^i) + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,pow_succ]; omega

lemma interval_bound (j k : ℕ) :
    (∑ i ∈ Icc j k, (2:ℕ)^(k-i)) ≤ 2*2^(k-j) := by
  have hi : Set.InjOn (fun i => k-i) (Icc j k : Finset ℕ) := by
    intro a ha b hb h
    change k-a = k-b at h
    have h₁ := (mem_Icc.mp ha).2
    have h₂ := (mem_Icc.mp hb).2
    omega
  have hs : (Icc j k).image (fun i => k-i) ⊆ range (k-j+1) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have hh := (mem_Icc.mp ha).1
    rw [mem_range]
    omega
  have hu := sum_le_sum_of_subset_of_nonneg (f:=fun i => (2:ℕ)^i) hs (fun _ _ _ => Nat.zero_le _)
  rw [sum_image hi] at hu
  have hx := geometric (k-j+1)
  rw [pow_succ' 2 (k-j)] at hx
  omega

lemma weighted_peak (hk : j ≤ k) (f : ℕ → ℕ) :
    ∃ i ∈ Icc j k, (∑ l ∈ Icc j k, 8^(k-l) * f l) ≤
      (2*2^(k-j)) * (4^(k-i) * f i) := by
  have hn : (Icc j k).Nonempty := ⟨j,mem_Icc.mpr ⟨le_rfl,hk⟩⟩
  obtain ⟨i,hi,hm⟩ := exists_max_image (Icc j k) (fun l => 4^(k-l)*f l) hn
  refine ⟨i,hi,le_trans ?_ (Nat.mul_le_mul_right _ (interval_bound j k))⟩
  rw [sum_mul]
  refine sum_le_sum fun l hl => ?_
  rw [show 8 = (2:ℕ)*4 by norm_num,mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ (hm l hl)

lemma cancel_peak {x : ℕ} (hj : j ≤ k) (hi : i ≤ k)
    (h : d * 8^k ≤ 64 * (2*2^(k-j)) * (4^(k-i) * x)) :
    d*2^j*4^i ≤ 128*x := by
  have he : 2^(k-j)*2^j*(4^(k-i)*4^i) = (8:ℕ)^k := by
    rw [← pow_add,← pow_add,Nat.sub_add_cancel hj,Nat.sub_add_cancel hi,← mul_pow]
    norm_num
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (8:ℕ)^k)
  linarith only [Nat.mul_le_mul_right (2^j*4^i) h,congrArg ((128*x) * ·) he]

theorem window (hp : Projection e) (hd : (d:ℝ) ≤ drift (response C e))
    (hs : 2*C.size+1 ≤ a*d) (hk : j ≤ k) (ha : a*64^j ≤ 32*8^k)
    (he : 2*(P.card+1)*(a*64^j) ≤ d) :
    ∃ i ∈ Icc j k, d*2^j*4^i ≤ 128 * SatBand.clippedCost C e (64^i) P := by
  have h₁ := single hp hd hs (one_le_pow₀ (by norm_num : 1 ≤ (64:ℕ)) (n:=j)) P
  have h₂ := weighted_bound hk ha C e P
  obtain ⟨i,hi,hm⟩ := weighted_peak hk (fun i => SatBand.clippedCost C e (64^i) P)
  refine ⟨i,hi,cancel_peak hk (mem_Icc.mp hi).2 ?_⟩
  linarith only [Nat.mul_le_mul_left (8^k) h₁,Nat.mul_le_mul_left (8^k) he,h₂,hm]

lemma rate (hn : 0 < n) (g : ℕ) :
    2*g+1 ≤ (2*g/n+1)*n ∧ (2*g/n+1)*n ≤ 2*g+n := by
  have ht := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self (2*g/n))
  have hx := Nat.div_mul_le_self (2*g) n
  rw [add_mul,one_mul]
  exact ⟨by rw [Nat.succ_mul (2*g/n) n] at ht;omega,by omega⟩

lemma ratio_window (hn : 64 ≤ n) (hp : Projection e)
    (hg : (n:ℝ) ≤ drift (response C e))
    (he : 2*(P.card+1)*(2*C.size+n)*64^j ≤ n^2) :
    ∃ i ∈ Icc j (Nat.log 8 n), n*2^j*4^i ≤ 128 * SatBand.clippedCost C e (64^i) P := by
  let a := 2*C.size/n+1
  obtain ⟨ha,hr⟩ := rate (by omega : 0 < n) C.size
  have hv : 2*(P.card+1)*(a*64^j) ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < n)
    unfold a
    linarith only [he,Nat.mul_le_mul_left (2*(P.card+1)*64^j) hr]
  have ht : a*64^j ≤ n :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans hv
  have hj : j ≤ Nat.log 8 n := by
    apply (Nat.le_log_iff_pow_le (by norm_num) (by omega : n ≠ 0)).mpr
    exact (Nat.pow_le_pow_left (by norm_num : 8 ≤ 64) _).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans ht)
  have hk : n ≤ 32*8^(Nat.log 8 n) := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 8) n
    rw [pow_succ'] at hh
    omega
  exact window hp hg ha hj (ht.trans hk) hv

lemma bin (hM : 0 < M) (he : 2*M ≤ n^2) :
    ∃ j : ℕ, 2*M*64^j ≤ n^2 ∧ n^2 ≤ 128*M*64^j := by
  let z := n^2/(2*M)
  have hu : 0 < 2*M := by positivity
  have hz : 0 < z := Nat.div_pos he hu
  refine ⟨Nat.log 64 z,?_,?_⟩
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hu).mp (Nat.pow_log_le_self _ hz.ne')
  have ht := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 64) z)
  rw [pow_succ' 64 (Nat.log 64 z)] at ht
  linarith only [ht]

lemma sixth (hM : n^2 ≤ 128*M*64^j) (hx : n*2^j*4^i ≤ 128*m) :
    n^8 * (64^i)^2 ≤ 128^7 * M * m^6 := by
  have hv := Nat.pow_le_pow_left hx 6
  rw [mul_pow,mul_pow,mul_pow,
    ← pow_mul (2:ℕ),mul_comm j,pow_mul,
    ← pow_mul (4:ℕ),mul_comm i,pow_mul] at hv
  have ht : (4^6)^i = ((64:ℕ)^i)^2 := by
    rw [← pow_mul (64:ℕ),mul_comm i,pow_mul (64:ℕ)]
    rfl
  rw [ht] at hv
  norm_num at hv
  linarith only [Nat.mul_le_mul_right (n^6*(64^i)^2) hM,Nat.mul_le_mul_left (128*M) hv]

theorem sixth_power (hn : 64 ≤ n) (hp : Projection e)
    (hg : (n:ℝ) ≤ drift (response C e))
    (he : 2*((P.card+1)*(2*C.size+n)) ≤ n^2) :
    ∃ i ≤ Nat.log 8 n, n^8 * (64^i)^2 ≤
      128^7 * ((P.card+1)*(2*C.size+n)) * (SatBand.clippedCost C e (64^i) P)^6 := by
  have ht : 0 < (P.card+1)*(2*C.size+n) := by
    have hn' : 0 < n := by omega
    positivity
  obtain ⟨j,hl,hu⟩ := bin ht he
  obtain ⟨i,hi,hx⟩ := ratio_window hn hp hg (j:=j) (P:=P) (by linarith only [hl])
  exact ⟨i,(mem_Icc.mp hi).2,sixth hu hx⟩



end QGCT.Quantum.SatMoment
