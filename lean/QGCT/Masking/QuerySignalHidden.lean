module

public import QGCT.Masking.QuerySignalCluster

/-!
# Flexible low-order ambiguity at fixed structural depth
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

def hiddenCost (r n : ℕ) := 6*(n+1)^(r+1)+2*n+5

def Truncated (r : ℕ) (f g : BooleanFunction n) :=
  ∀ d, d < 2^(r+1) ∨ Odd d → ∀ xs : Fin d → BitString n, moment f xs = moment g xs

def Hidden (n m r k j : ℕ) :=
  ∃ (S : Set (BooleanFunction n)) (g : BooleanFunction n), g ∈ S ∧
    size g ≤ hiddenCost r n ∧ Tree m r g ∧ 2^(2^j) ≤ S.ncard ∧
    ∀ f ∈ S, ∀ v ∈ S, Truncated r f v ∧ Sparse k f v

theorem Truncated.to_pair (hf : Truncated r f g) {v : BooleanFunction n}
    (hv : Truncated r v g) : Truncated r f v :=
  fun d hd xs => (hf d hd xs).trans (hv d hd xs).symm

theorem Truncated.reads (h : Truncated r f g) (ha : 0<a) (hw : ¬ Present W r n) :
    Mixed.Reads W a n f g := by
  intro d c hc xs
  have he : moment f xs ^ c = moment g xs ^ c := by
    rcases Nat.eq_zero_or_pos c with rfl|hp
    · simp
    apply congrArg (·^c)
    apply h
    rcases Nat.even_or_odd d with he|ho
    · left
      by_contra! hh
      obtain ⟨t,ht⟩ := he
      rw [pow_succ] at hh
      exact hw ⟨t,by omega,c-1,by rw [Nat.sub_add_cancel hp,show 2*t=d by omega]; exact hc⟩
    exact .inr ho
  rw [he,sub_self,abs_zero,zero_div]
  positivity

theorem truncated_balance (h : EvenAgreement f g (2^r-1)) :
    Truncated r (balance f) (balance g) := by
  intro d hd xs
  rcases hd with hd|ho
  · apply Noise.balance_agree h
    rw [pow_succ] at hd
    omega
  rw [Noise.balanced_odd _ ho,Noise.balanced_odd _ ho]

theorem truncated_branch (h : EvenAgreement f g (2^1-1)) (p : ℕ) :
    Truncated 1 (branch (balance f) (balance g) p) (branch (balance g) (balance g) p) := by
  intro d hd xs
  rcases Nat.even_or_odd d with he|ho
  · have hh := hd.resolve_right (by exact Nat.not_odd_iff_even.mpr he)
    obtain ⟨t,ht⟩ := he
    rcases (show d = 0 ∨ d = 2 by norm_num at hh; omega) with rfl|rfl
    · simp [moment]
    exact branch_pair (fun ys => (Noise.balance_agree h) _ (by decide) ys) p xs
  rw [branch_odd _ _ ho,branch_odd _ _ ho]

theorem Cluster.hidden (h : Cluster n r k j) (hm : 0<m) (hn : m≤n+1) :
    Hidden (n+1) m r k j := by
  obtain ⟨S,g,hg,hl,hc,he,hs⟩ := h
  refine ⟨balance '' S,balance g,Set.mem_image_of_mem _ hg,?_,low_tree hl.balance hm hn,?_,?_⟩
  · have hh := hl.balance.size
    unfold hiddenCost
    omega
  · rw [Set.ncard_image_of_injective _ (Noise.balance_injective _)]
    exact hc
  rintro _ ⟨f,hf,rfl⟩ _ ⟨v,hv,rfl⟩
  exact ⟨(truncated_balance (he f hf)).to_pair (truncated_balance (he v hv)),
    (hs f hf v hv).balance⟩

theorem Cluster.switched (h : Cluster n 1 k j) (p : ℕ) :
    Hidden (n+1+(p+1)) (p+2) 1 (k+p) j := by
  obtain ⟨S,g,hg,hl,hc,he,hs⟩ := h
  let J := fun v => branch (balance v) (balance g) p
  have hi : Function.Injective J :=
    (branch_injective _ _).comp (Noise.balance_injective _)
  refine ⟨J '' S,J g,Set.mem_image_of_mem _ hg,?_,?_,?_,?_⟩
  · rw [show J g = _ from branch_same _ _]
    apply (split_size ..).trans
    have hh := hl.balance.size
    have ht := trigger_size p
    unfold hiddenCost
    have hu : 6*(n+1+1)^(1+1) ≤ 6*(n+1+(p+1)+1)^(1+1) := by gcongr <;> omega
    omega
  · rw [show J g = _ from branch_same _ _,show p+2=1+(p+1) by omega]
    exact split_tree hl.balance _ (by decide) (by omega)
  · rw [Set.ncard_image_of_injective _ hi]
    exact hc
  rintro _ ⟨f,hf,rfl⟩ _ ⟨v,hv,rfl⟩
  exact ⟨(truncated_branch (he f hf) p).to_pair (truncated_branch (he v hv) p),
    (hs f hf v hv).balance.branch _ _⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
