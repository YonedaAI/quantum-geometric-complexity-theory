module

public import QGCT.Quantum.NonlinearSilent

/-!
# Recovering coordinates from a common record and local observations
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo

open scoped Classical

variable {I K V : Type} [Fintype I] [Fintype K] {S : Finset I} {A : Finset V}
    {θ : (I → Bool) → K} {h : ℕ}

theorem Price.charge [Fintype V] (a : Price θ h) (u : (I → Bool) → V)
    (hc : ∀ x y, θ x = θ y → u x = u y → x = y)
    (price : (I → Bool) → I → ℕ)
    (hp : ∀ x, ∀ i ∈ S, u (Echo.flip x i) ≠ u x → 1 ≤ price x i) :
    S.card*Fintype.card (I → Bool) ≤ h*Fintype.card (I → Bool) +
      ∑ x, ∑ i ∈ S, price x i := by
  have hf (x) (_ : x ∈ (univ : Finset (I → Bool))) :
      S.card ≤ (univ.filter fun i => u (Echo.flip x i) = u x).card + ∑ i ∈ S, price x i := by
    let T := univ.filter fun i => u (Echo.flip x i) = u x
    have h₁ : (S \ T).card ≤ ∑ i ∈ S, price x i := by
      apply le_trans _ (sum_le_sum_of_subset (f:=price x) (show S \ T ⊆ S from sdiff_subset))
      simpa using sum_le_sum (s:=S \ T) fun i hi =>
        hp x i (mem_sdiff.mp hi).1 (fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,e⟩))
    have := card_le_card_sdiff_add_card (s:=S) (t:=T)
    change _ ≤ T.card + _
    omega
  have hs := sum_le_sum hf
  rw [sum_const,card_univ,smul_eq_mul,mul_comm,sum_add_distrib] at hs
  exact hs.trans (Nat.add_le_add_right (a.silent u hc) _)


variable {Z : Type} [Fintype Z] {f : (I → Bool) → V → Z}

lemma Price.decodable (a : Price θ h)
    (hd : ∀ x y, θ x = θ y → (∀ v ∈ A, f x v = f y v) → ∀ i ∈ S, x i = y i) :
    S.card*Fintype.card (I → Bool) ≤ h*Fintype.card (I → Bool) + Echo.cost f S A := by
  let u (x : I → Bool) : (↥(Sᶜ) → Bool) × (↥A → Z) :=
    (fun i => x i,fun v => f x v)
  have hc (x y) (hθ : θ x = θ y) (hu : u x = u y) : x = y := by
    funext i
    by_cases hi : i ∈ S
    · exact hd _ _ hθ (fun v hv => congrFun (congrArg Prod.snd hu) ⟨v,hv⟩) i hi
    exact congrFun (congrArg Prod.fst hu) ⟨i,mem_compl.mpr hi⟩
  refine a.charge u hc (fun x i => ∑ v ∈ A, paid f x i v) ?_
  intro x i hi hn
  apply site_charge
  by_contra! hf
  apply hn
  apply Prod.ext
  · funext j
    exact flip_other _ (ne_of_mem_of_not_mem hi (mem_compl.mp j.property)).symm
  funext v
  exact hf v v.property



end QGCT.Quantum.Nonlinear
