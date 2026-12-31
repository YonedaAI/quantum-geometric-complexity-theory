module

public import QGCT.Masking.QuerySignalBlocks

/-!
# Repeated switches attaining arbitrarily small exponential edit fractions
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

def Stack (n m j l : ℕ) :=
  ∃ (S : Set (BooleanFunction n)) (g : BooleanFunction n), g ∈ S ∧
    size g ≤ 6*(n+1)^2 ∧ LocalDerivative m g ∧ 2^(2^j) ≤ S.ncard ∧
    (∀ f ∈ S, EvenAgreement f g 1) ∧
    ∀ f ∈ S, ∀ v ∈ S, Noise.edits f v ≤ 2^(2*(j+1)+l)

theorem stack_start (hm : 2*(j+1) ≤ m) : Stack (2*(j+1)) m j 0 := by
  obtain ⟨S,g,hg,hl,hc,he,_⟩ := cluster (r:=1) (k:=0) (j:=j) (m:=j+1)
    (n:=2*(j+1)) (by omega) (by simp)
  refine ⟨S,g,hg,(Nat.le_add_right ..).trans hl.size,local_short hm g,hc,he,fun f _ v _ => Noise.edits_le ..⟩

theorem Stack.weaken (h : Stack n m j l) (hl : l≤t) : Stack n m j t := by
  obtain ⟨S,g,hg,hs,hh,hc,he,hu⟩ := h
  exact ⟨S,g,hg,hs,hh,hc,he,fun f hf v hv => (hu _ hf _ hv).trans
    (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem Stack.switch (h : Stack n m j l) (hp : p+1≤m) :
    Stack (n+(p+1)) m j (l+1) := by
  obtain ⟨S,g,hg,hs,hh,hc,he,hu⟩ := h
  let J := fun f => branch f g p
  refine ⟨J '' S,J g,Set.mem_image_of_mem _ hg,?_,?_,?_,?_,?_⟩
  · rw [show J g = _ from branch_same _ _]
    apply (split_size ..).trans
    have ht := trigger_size p
    nlinarith only [ht,hs,Nat.zero_le p,Nat.zero_le n,Nat.zero_le (n*p),Nat.zero_le (p^2)]
  · rw [show J g = _ from branch_same _ _]
    exact hh.split (local_short hp _)
  · rwa [Set.ncard_image_of_injective _ (branch_injective _ _)]
  · rintro _ ⟨f,hf,rfl⟩
    exact branch_pair (he _ hf) p
  rintro _ ⟨f,hf,rfl⟩ _ ⟨v,hv,rfl⟩
  unfold J
  rw [branch_edits,← Nat.add_assoc,pow_succ']
  exact Nat.mul_le_mul_left _ (hu f hf v hv)

theorem stack_grow (hm : 2*(j+1) ≤ m) (hn : 2*(j+1) ≤ n)
    (ht : n ≤ 2*(j+1)+l*m) : Stack n m j l := by
  induction l generalizing n with
  | zero =>
    rw [Nat.zero_mul,add_zero] at ht
    rw [le_antisymm ht hn]
    exact stack_start hm
  | succ l ih =>
    by_cases hx : n ≤ 2*(j+1)+l*m
    · exact (ih hn hx).weaken (Nat.le_succ _)
    rw [Nat.succ_mul l m] at ht
    obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_lt (lt_of_not_ge hx)
    rw [hp,Nat.add_assoc _ p 1]
    exact (ih (Nat.le_add_right ..) le_rfl).switch (by omega)

/-- A single cheap reference and a cluster with pairwise edit bound in raw entries. -/
def Cloud (n m r j q : ℕ) :=
  ∃ (S : Set (BooleanFunction n)) (g : BooleanFunction n), g ∈ S ∧
    size g ≤ hiddenCost r n ∧ Tree m r g ∧ 2^(2^j) ≤ S.ncard ∧
    ∀ f ∈ S, ∀ v ∈ S, Truncated r f v ∧ Noise.edits f v ≤ q

theorem cloud_one (hm : 2*(j+1) ≤ m) (hn : m ≤ n) (ht : n ≤ l*m)
    (hq : 2^(2*(j+1)+l+1) ≤ q) : Cloud (n+1) m 1 j q := by
  obtain ⟨S,g,hg,hs,hh,hc,he,hu⟩ := stack_grow (l:=l) hm (hm.trans hn) (by omega)
  refine ⟨balance '' S,balance g,Set.mem_image_of_mem _ hg,?_,
    hh.balance.tree (by omega),?_,?_⟩
  · apply (Magnitude.balanced_size _).trans
    unfold hiddenCost
    norm_num
    nlinarith only [hs,Nat.zero_le n]
  · rwa [Set.ncard_image_of_injective _ (Noise.balance_injective _)]
  rintro _ ⟨f,hf,rfl⟩ _ ⟨v,hv,rfl⟩
  refine ⟨(truncated_balance (r:=1) (he _ hf)).to_pair (truncated_balance (he _ hv)),?_⟩
  rw [balance_edits]
  rw [pow_succ'] at hq
  exact (Nat.mul_le_mul_left _ (hu f hf v hv)).trans hq

end Coherent.Quotients.Fusion

end QGCT.Masking
