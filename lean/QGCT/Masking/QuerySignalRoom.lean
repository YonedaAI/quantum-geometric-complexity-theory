module

public import QGCT.Masking.QuerySignalCloudLaw

/-!
# Lower bounds under a variable raw edit tolerance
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

variable {β γ δ : ℝ}

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

variable {e : ℕ → ℝ}

variable {E₀ E₁ : Gauge}

open Noise (oneBit)

theorem dense_cloud_zero (hα : 0<α) (hl : α<1) : CloudAt α 0 := by
  refine ⟨1,1,by decide,?_⟩
  filter_upwards [width_lower hα 1] with n hn
  have hu := within hl.le n
  cases n with
  | zero => simp [width] at hn
  | succ n =>
    intro j hj
    let S := {f : BooleanFunction n | Noise.edits f (emptyTable n) ≤ 2^j}
    refine ⟨balance '' S,balance (emptyTable n),Set.mem_image_of_mem _ (by simp [S,Noise.edits]),
      (Magnitude.balanced_size _).trans ((Nat.add_le_add_right (zero_size n) 4).trans ?_),
      leading_tree hn hu 0,?_,?_⟩
    · unfold hiddenCost
      omega
    · rw [Set.ncard_image_of_injective _ (Noise.balance_injective n)]
      exact Noise.edits_card _ (Nat.pow_le_pow_right (by decide) (by omega))
    rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩
    refine ⟨truncated_balance (r:=0) (by intro xs;simp [moment]),?_⟩
    have hh := Noise.weight_add f g
    rw [Noise.weight_combine] at hh
    have hw (u : BooleanFunction n) : weight u = Noise.edits u (emptyTable n) := by
      simp [weight,Noise.edits,emptyTable]
    rw [hw,hw] at hh
    rw [balance_edits,one_mul,pow_succ',pow_succ']
    change Noise.edits f (emptyTable n) ≤ 2^j at hf
    change Noise.edits g (emptyTable n) ≤ 2^j at hg
    omega

def EditRoom (M : Magnitude.Tests) (Q : ℕ → ℕ) :=
  ∀ᶠ n in atTop, ∀ f g, Noise.edits f g ≤ Q n → M n f g

theorem CloudAt.minimum (h : CloudAt α r) (hα : 0<α) (ha : Base A)
    (hm : EditRoom M Q) (hw : EvenCap W) (he : NonnegOn W E₀)
    (hp : PackingAt α r A (pair (ReadsAt W E₀) M)) :
    Fits A (fun n => min (allowance W E₀ r n) (Q n)) := by
  obtain ⟨c,l,hc,hh⟩ := h
  obtain ⟨s,hs,ht⟩ := hw
  obtain ⟨γ,hγ,hg⟩ := block_width hα (by norm_num : (0:ℝ)<1/2) (by norm_num) hc l
  let T := fun n => 2*(s n+1)*2^(c+l)
  apply blockMass_fits ha hc hγ (show PolynomiallyBounded T by unfold T;fun_prop)
    (Eventually.of_forall fun n => by unfold T;positivity)
    (fun _ => (min_le_left ..).trans allowance_le)
  apply hp
  refine ⟨hiddenCost r,by unfold hiddenCost;fun_prop,?_⟩
  filter_upwards [hh,ht,hg,he,hm] with n hu hd hx hε hm'
  let q := min (allowance W E₀ r n) (Q n)
  let j := blockIndex c (width γ n) (T n) q
  have hj : j ≤ width γ n := min_le_right ..
  have h₁ : c*(j+1) ≤ width α n := (Nat.mul_le_mul_left c (Nat.add_le_add_right hj 1)).trans hx.1
  obtain ⟨S,g,hg,hc',hg',hs',hS⟩ := hu j h₁
  rcases Nat.eq_zero_or_pos j with hz|hj'
  · refine ⟨{g},g,by simp,hc',hg',?_,?_⟩
    · change 2^(2^j-1) ≤ _
      simp [hz]
    rintro _ (rfl : _ = _) _ (rfl : _ = _)
    refine ⟨?_,hm' _ _ (by simp [Noise.edits])⟩
    intro d c hc xs
    rw [sub_self,abs_zero]
    exact hε _ _ hc
  refine ⟨S,g,hg,hc',hg',(Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1)).trans hs',?_⟩
  intro f hf u hu
  obtain ⟨h₄,h₅⟩ := hS _ hf _ hu
  have hq : 2*(s n+1)*2^(c*(j+1)+l) ≤ q := by
    apply le_trans _ (blockIndex_enough hc (by unfold T;positivity) hj')
    change _ ≤ T n*2^(c*j)
    unfold T
    rw [Nat.mul_succ c j,add_assoc,pow_add,mul_comm (2^(c*j)),← mul_assoc]
  have hv := (Nat.mul_le_mul_left _ h₅).trans hq
  exact ⟨h₄.near hd hε ((Nat.mul_le_mul_right _ (by omega : 2*s n≤2*(s n+1))).trans
    (hv.trans (min_le_left ..))),hm' _ _ ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (hv.trans (min_le_right ..)))⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
