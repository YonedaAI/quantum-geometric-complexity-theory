module

public import QGCT.Quantum.SatMomentSufficient

/-!
# The optimal sum of square roots with arbitrary deletions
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

def width (j : ℕ) := 2^(2^j+j+2)
def groups (j : ℕ) := 2^(2^j+1)

lemma width_dyadic (j : ℕ) : Dyadic (width j) := ⟨_,rfl⟩
lemma groups_dyadic (j : ℕ) : Dyadic (groups j) := ⟨_,rfl⟩

lemma width_step (j : ℕ) : width (j+1) = groups j * width j := by
  rw [width,groups,width,← pow_add,pow_succ 2 j]
  congr 1
  omega

lemma groups_step (j : ℕ) : 2 * groups (j+1) = groups j ^ 2 := by
  rw [groups,groups,← pow_succ',← pow_mul,pow_succ 2 j]
  congr 1
  omega

lemma dyadic_minimum {A : Finset (Fin n)} (hb : Dyadic b) (h : Fits A b) :
    Nat.sqrt (minimum (parityOn A)) ≤ b := by
  obtain ⟨k,rfl⟩ := hb
  exact (Nat.sqrt_le_sqrt (SatBlock.minimum_le h)).trans_eq (by rw [sq,Nat.sqrt_eq])

theorem root_lower (hp : Projection e) (hc : Within C e r) (hr : 0 < r)
    (hD : P.card ≤ D) (hn : 196*r*(D+1) ≤ n) :
    span n r D * n ≤ 53*SatMoment.roots C e P := by
  obtain ⟨hh,_,hy⟩ := length_conditions hr hD hn
  have hd : (n:ℝ) ≤ drift (response C e) := by rw [hc.1];exact parity_sensitivity _
  have hs := hc.slots hr hh
  have ht : n ≤ 8*SatMoment.roots C e P := by
    have hv := single hp hd hs le_rfl P
    have hu := sum_le_sum (s:=signals C \ P) fun w _ => fee_root (49*r) 1 (least C e w univ)
    rw [← mul_sum] at hu
    unfold SatMoment.roots
    linarith only [hv,hu,hy]
  rcases le_total (tiers (n/(D+1))) (tiers r + 5) with hx|hx
  · have h : span n r D ≤ 6 := by unfold span;omega
    linarith only [ht,Nat.mul_le_mul_right n h,Nat.zero_le (SatMoment.roots C e P)]
  let k := tiers (n/(D+1)) - (tiers r + 5)
  have he : tiers (n/(D+1)) = tiers r + 5 + k := by unfold k;omega
  have hl := many hp hd hs (active_scales hD hn hr he)
  rw [show span n r D = 6 + k by unfold span;omega]
  linarith only [ht,hl]

def startTier (r : ℕ) := tiers r - 1

lemma small_groups (j : ℕ) : 2 * groups j ≤ width j := by
  rw [groups,width,← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma start_width (hr : 2 ≤ r) : width (startTier r) ≤ 4*r := by
  rcases eq_zero_or_pos (tiers r) with h|h
  · rw [startTier,h]
    norm_num [width]
    omega
  have hh := tiers_lower hr
  rw [show tiers r = startTier r+1 by unfold startTier;omega,pow_succ 2 (startTier r)] at hh
  refine le_trans ?_ (Nat.mul_le_mul_left 4 hh)
  rw [width,show 4 = (2:ℕ)^2 by norm_num,← pow_add]
  exact Nat.pow_le_pow_right (by norm_num)
    (by have := Nat.lt_two_pow_self (n:=startTier r);omega)

lemma root_base (e : BitString n → BitString L) (h : ∀ m, η m ≤ Nat.sqrt m)
    (hb : Dyadic b) : Cached e η b (2*b^2) b := by
  intro i c S A hS hR hA
  have hp := (h _).trans (dyadic_minimum hb hA)
  obtain ⟨k,rfl⟩ := hb
  have hh : Fits A (2^k*1) := by simpa using hA
  obtain ⟨T,hT,ht⟩ := (SatBlock.singleton e η).emit hS hR hh
  have hv := ht.publish hp
  exact ⟨_,hT.trans (Set.subset_insert _ _),Set.mem_insert _ _,by simpa using hv⟩

lemma first_tier (e : BitString n → BitString L) (hr : 0 < r) :
    ∃ g, g + 4*groups (startTier r) ≤ 10*r*width (startTier r) ∧
      ∀ η : ℕ → ℕ, (∀ m, η m ≤ Nat.sqrt m) →
        Cached e η (width (startTier r)) g (16 * width (startTier r)) := by
  by_cases hx : r = 1
  · subst r
    refine ⟨28,by norm_num [width,startTier,tiers,groups],?_⟩
    intro η h
    exact balanced e (fun i => (h i).trans (Nat.sqrt_le_self _)) 3
  have hh := start_width (by omega : 2 ≤ r)
  refine ⟨2*width (startTier r)^2,?_,?_⟩
  · linarith only [Nat.mul_le_mul_left (width (startTier r)) hh,
      small_groups (startTier r),Nat.le_mul_of_pos_left (width (startTier r)) hr]
  exact fun _ h => (root_base e h (width_dyadic _)).weaken le_rfl (by omega)

theorem tier_cache (e : BitString n → BitString L) (hr : 0 < r) (hj : startTier r ≤ j) :
    ∃ g, g + 4*groups j ≤ 10*r*width j ∧
      ∀ η : ℕ → ℕ, (∀ m, η m ≤ Nat.sqrt m) →
        Cached e η (width j) g ((16+(j-startTier r))*width j) := by
  induction j, hj using Nat.le_induction with
  | base => simpa using first_tier e hr
  | succ j hj ih =>
    obtain ⟨g,hg,hc⟩ := ih
    refine ⟨groups j*g+2*(groups j)^2,?_,?_⟩
    · rw [width_step]
      linarith only [groups_step j,Nat.mul_le_mul_left (groups j) hg]
    intro η h a c S A hS hR hA
    have hs := (h _).trans (dyadic_minimum (width_dyadic _) hA)
    rw [width_step] at hA ⊢
    obtain ⟨T,hT,ht⟩ := (hc η h).emit (k:=2^j+1) hS hR hA
    have hu : Ready e η T [parityOn A]
        (a+groups j*g+2*(groups j)^2) (c+groups j*((16+(j-startTier r))*width j)) := ht
    have hv := hu.publish hs
    rw [width_step] at hv
    refine ⟨_,hT.trans (Set.subset_insert _ _),Set.mem_insert _ _,
      hv.weaken (by omega) ?_⟩
    rw [show j+1-startTier r = j-startTier r+1 by omega]
    exact le_of_eq (by ring)

lemma tier_ceiling (hn : n < 2^(2^(j+1))*(D+1)) (hD : D+1 ≤ 8*H) :
    n ≤ H*width (j+1) := by
  have hh : 8*2^(2^(j+1)) ≤ width (j+1) := by
    rw [width,show 8 = (2:ℕ)^3 by norm_num,← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  linarith only [hn,Nat.mul_le_mul_left H hh,Nat.mul_le_mul_left (2^(2^(j+1))) hD]

lemma choose_tier (hh : H*width t ≤ n) (hu : n ≤ H*width (k+1)) (ht : t ≤ k) :
    ∃ j, t ≤ j ∧ j ≤ k ∧ H*width j ≤ n ∧ n ≤ H*width (j+1) := by
  have he : ∃ j, t ≤ j ∧ n ≤ H*width (j+1) := ⟨k,ht,hu⟩
  let j := Nat.find he
  have hj : t ≤ j ∧ n ≤ H*width (j+1) := Nat.find_spec he
  have hk : j ≤ k := Nat.find_min' he ⟨ht,hu⟩
  refine ⟨j,hj.1,hk,?_,hj.2⟩
  by_cases h : j = t
  · rwa [h]
  by_contra! h₁
  have hv : j ≤ j-1 := Nat.find_min' he ⟨by omega, by rw [Nat.sub_add_cancel (by omega)];exact h₁.le⟩
  omega

lemma root_layout (hr : 0 < r) (hn : 196*r*(D+1) ≤ n) :
    ∃ j H m, startTier r ≤ j ∧ j ≤ tiers (n/(D+1)) ∧ Dyadic H ∧ Dyadic m ∧
      (H = 1 ∨ 4*H ≤ D) ∧ H ≤ n ∧ m ≤ groups j ∧
      n ≤ H*(m*width j) ∧ H*(m*width j) ≤ 2*n := by
  obtain ⟨H,hH,he,h₁,h₂⟩ := group_count D
  have hs := (Nat.mul_le_mul_left (196*r) h₁).trans hn
  have hh := (Nat.le_mul_of_pos_left H (by omega : 0 < 196*r)).trans hs
  have hw : width (startTier r) ≤ 196*r := by
    by_cases h : r = 1
    · subst r
      norm_num [width,startTier,tiers]
    exact (start_width (by omega : 2 ≤ r)).trans (by omega)
  have hv := (Nat.le_div_iff_mul_le (Nat.succ_pos D)).mpr hn
  have ht : startTier r ≤ tiers (n/(D+1)) := (Nat.sub_le _ 1).trans
    (Nat.log_mono_right (Nat.log_mono_right ((by omega : r ≤ 196*r).trans hv)))
  have hu := (Nat.div_lt_iff_lt_mul (Nat.succ_pos D)).mp (tiers_upper (n/(D+1)))
  have hx : H*width (startTier r) ≤ n := by
    rw [mul_comm H]
    exact (Nat.mul_le_mul_right _ hw).trans hs
  obtain ⟨j,hj,hk,hb,hc⟩ := choose_tier hx (tier_ceiling hu h₂) ht
  have hp := Nat.mul_pos hH.pos (width_dyadic j).pos
  obtain ⟨m,hm,hl,hm',hmin⟩ := cover hp hb le_rfl
  rw [pow_one] at hl
  rw [pow_one,pow_one] at hm'
  have hg : m ≤ groups j := by
    apply hmin _ (groups_dyadic _)
    rw [pow_one,mul_assoc,mul_comm (width j),← width_step]
    exact hc
  exact ⟨j,H,m,hj,hk,hH,hm,he,hh,hg,by linarith only [hl],by linarith only [hm']⟩

theorem root_upper (ha : ∀ x, e x ∘ a = x) (hr : 0 < r) (hn : 196*r*(D+1) ≤ n) :
    ∃ (C : Circuit signature L 1) (P : Finset (Pins C)),
      P.card ≤ D ∧ Within C e r ∧ SatMoment.roots C e P ≤ 102*span n r D*n := by
  obtain ⟨j,H,m,hj,hk,hH,hm,he,hh,hm',hl,hu⟩ := root_layout hr hn
  obtain ⟨g,hg,hc⟩ := tier_cache e hr hj
  have hw := (width_dyadic j).pos
  have hn' := hH.pos.trans_le hh
  obtain ⟨C,P,hP,hC,hsize,hret⟩ := combine ha hn' (by positivity) hc hm hH he hl
  refine ⟨C,P,hP,⟨hC,?_⟩,?_⟩
  · linarith only [hsize,Nat.mul_le_mul_left (H*m) hg,Nat.mul_le_mul_left (H*m) hm',
      Nat.mul_le_mul_left r hu,hh,Nat.le_mul_of_pos_left n hr,Nat.zero_le (H*m*m)]
  have hs : 16+(j-startTier r) ≤ 17*span n r D := by
    unfold startTier span
    omega
  change retained C e P Nat.sqrt ≤ _
  linarith only [hret,Nat.mul_le_mul_left (16+(j-startTier r)) hu,Nat.mul_le_mul_right n hs]



end QGCT.Quantum.SatMoment
