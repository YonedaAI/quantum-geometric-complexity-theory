module

public import QGCT.Gap.HamiltonExpose

/-!
# Unrestricted finite-batch lower bounds for directed Hamiltonicity

In addition to the support bound of m(m−1)−1 per copy we get
one extra half gate per exposed arc. Each of those contributions
is separately rounded up, even with auxiliary pools.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Hamilton

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics

variable {m : ℕ} {U A : Finset (Fin m)} {u v w i j : Fin m}
  {σ : Equiv.Perm (Fin m)} {x : BitString (m*m)} {z : BitString m}

theorem uses_arc (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v) :
    Uses (graph U) (arc u v) := by
  simpa only [row_empty] using outgoing hu hv hne (notMem_empty _) (fun _ => false)

theorem pin_simple {n : ℕ} (i : Fin n) (b : Bool) : Simple (pin i b) := by
  intro j h
  by_cases he : j = i
  · subst j
    exact (h ⟨b,funext fun _ => by simp [pin]⟩).elim
  exact ⟨j,fun _ => Function.update_of_ne he _ _⟩

theorem first_charge (hh : 2 ≤ U.card) (N : ℕ) : Bound (graph U) N N := by
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hh
  let ρ := pin (arc i j) true
  have hl : Function.Surjective (graph U ∘ ρ) := by
    rintro (_|_)
    · refine ⟨fun _ => false,Bool.eq_false_iff.mpr fun h => ?_⟩
      obtain ⟨σ,_,hσ⟩ := graph_iff.mp h
      have ha : arc j (σ j) ≠ arc i j := fun he => hne (arc_eq.mp he).1.symm
      specialize hσ j hj
      simp [ρ,pin,ha] at hσ
    obtain ⟨σ,hσ,_⟩ := arc_exists hi hj hne
    refine ⟨fun _ => true,graph_iff.mpr ⟨σ,hσ,?_⟩⟩
    intro s _
    by_cases ht : arc s (σ s) = arc i j
    · rw [ht]
      simp [ρ,pin]
    exact Function.update_of_ne ht _ _
  have hp : Pinned ρ (arc i j) :=
    constant (a := true) (funext fun _ => by simp [ρ,pin])
  have hd : 1 ≤ (paid ρ {graph U}).card := card_pos.mpr
    ⟨_,charge hp (Set.mem_singleton _) (uses_arc hi hj hne) (live_of_surjective rfl hl)⟩
  have he := (Bound.zero (graph U ∘ ρ) N).restrict (pin_simple _ _) rfl hl hd
  simpa only [Nat.zero_add,Nat.mul_one] using he

def chargeCount (m N : ℕ) :=
  N*(m*(m-1)-1) + (m-2).choose 2 * ((N+1)/2)

theorem charge_step {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    chargeCount k N = chargeCount (k-1) N + N*(k+1) + (k-3)*((3*N+1)/2) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hk
  have he : (s+3)*(s+2)-1 = ((s+2)*(s+1)-1)+(s+3+1)+s := by
    have hh : (s+3)*(s+2) = (s+2)*(s+1)+(s+3+1)+s := by ring
    have hp : 1 ≤ (s+2)*(s+1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hh : (3*N+1)/2 = N+(N+1)/2 := by omega
  simp only [chargeCount,show s+3-1=s+2 by omega,show s+3-2=s+1 by omega,
    show s+3-3=s by omega,show s+2-1=s+1 by omega,show s+2-2=s by omega,
    Nat.choose_succ_succ,Nat.choose_one_right,he,hh]
  ring

theorem active_bound (hh : 2 ≤ U.card) (N : ℕ) : Bound (graph U) N (chargeCount U.card N) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases Nat.eq_or_lt_of_le hh with he|ht
    · simpa [chargeCount,← he] using first_charge hh N
    obtain ⟨u,v,w,p⟩ := plan_exists ht
    have h := ih _ (erase_ssubset p.hv) (by rw [card_erase_of_mem p.hv]; omega)
    rw [charge_step ht,← card_erase_of_mem p.hv]
    exact row_step p ht h

theorem bound (hm : 2 ≤ m) (N : ℕ) :
    Bound (directedHamiltonian m) N (chargeCount m N) := by
  have hh : 2 ≤ (univ : Finset (Fin m)).card := by simpa using hm
  simpa only [graph_univ,card_univ,Fintype.card_fin] using active_bound hh N

theorem binary_batch (hm : 2 ≤ m) (N : ℕ) :
    chargeCount m N ≤ Branch.binCost {directedHamiltonian m} N := (bound hm N).binary

theorem batch_lower (hm : 2 ≤ m) (N : ℕ) :
    chargeCount m N ≤ batchCost {directedHamiltonian m} N :=
  (Nat.le_add_right _ _).trans (bound hm N).batch

theorem reserve_bound (hm : 2 ≤ m) (R N : ℕ) :
    chargeCount m N ≤ reserveCost {directedHamiltonian m} R N := (bound hm N).reserve R

end QGCT.Gap.Slices.Cut.Hamilton
