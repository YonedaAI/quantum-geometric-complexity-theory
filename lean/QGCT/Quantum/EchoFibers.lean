module

public import QGCT.Quantum.EchoIso

/-!
# The influence cost of a decoder with global side information
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

variable {I : Type} [Fintype I] {x y z : I → Bool} {i j : I}
    {F G : Finset (I → Bool)} {h : ℕ}

open scoped Classical

variable {V W : Type} [Fintype V] {S : Finset I}
    {A : Type} [Fintype A] {r : ℕ}

lemma silent_edges (u : (I → Bool) → V) (θ : (I → Bool) → A)
    (he : Fintype.card A ≤ 2^h)
    (hc : ∀ x y, θ x = θ y → u x = u y → x = y) :
    ∑ x, (univ.filter fun i => u (flip x i) = u x).card ≤ h*Fintype.card (I → Bool) := by
  let F (v) := univ.filter fun x => u x = v
  have cost (v : V) : edges (F v) ≤ h*(F v).card := by
    apply edge_bound
    exact (card_le_card_of_injOn θ (t:=univ) (fun _ _ => mem_univ _) (fun x hx y hy e =>
      hc _ _ e ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))).trans
        ((card_univ : (univ : Finset A).card = Fintype.card A).le.trans he)
  let hm (x : I → Bool) := (univ.filter fun i => u (flip x i) = u x).card
  have hs' (v) : ∑ x ∈ F v, hm x ≤ ∑ _ ∈ F v, h := by
    rw [sum_const,smul_eq_mul,mul_comm]
    refine le_trans ?_ (cost v)
    apply sum_le_sum
    intro x hx
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp hi).2.trans (mem_filter.mp hx).2⟩⟩
  have hs := sum_le_sum (s:=univ) fun v _ => hs' v
  unfold F at hs
  rw [sum_fiberwise univ u hm,sum_fiberwise univ u (fun _ => h),sum_const,card_univ,smul_eq_mul,mul_comm] at hs
  exact hs

/-- A change on a position i in S is visible whenever the code distinguishes
the two words. Even arbitrary h-bit advice cannot hide more than h positions
on average. -/
theorem fiber_charge (u : (I → Bool) → V) (θ : (I → Bool) → A)
    (he : Fintype.card A ≤ 2^h) (hc : ∀ x y, θ x = θ y → u x = u y → x = y)
    (price : (I → Bool) → I → ℕ)
    (hp : ∀ x, ∀ i ∈ S, u (flip x i) ≠ u x → 1 ≤ price x i) :
    S.card*Fintype.card (I → Bool) ≤ h*Fintype.card (I → Bool) +
      ∑ x, ∑ i ∈ S, price x i := by
  have hf (x) (_ : x ∈ (univ : Finset (I → Bool))) :
      S.card ≤ (univ.filter fun i => u (flip x i) = u x).card + ∑ i ∈ S, price x i := by
    let T := univ.filter fun i => u (flip x i) = u x
    have h₁ : (S \ T).card ≤ ∑ i ∈ S, price x i := by
      apply le_trans _ (sum_le_sum_of_subset (f:=price x) (show S \ T ⊆ S from sdiff_subset))
      simpa using sum_le_sum (s:=S \ T) fun i hi =>
        hp x i (mem_sdiff.mp hi).1 (fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,e⟩))
    have := card_le_card_sdiff_add_card (s:=S) (t:=T)
    change _ ≤ T.card + _
    omega
  have hs := sum_le_sum hf
  rw [sum_const,card_univ,smul_eq_mul,mul_comm,sum_add_distrib] at hs
  exact hs.trans (Nat.add_le_add_right (silent_edges u θ he hc) _)

end QGCT.Quantum.Echo
