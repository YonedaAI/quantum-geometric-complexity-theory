module

public import QGCT.Gap.TwoCopyGap

/-!
# Gathering wires missing from at most one pool

Prepare one finished target and one auxiliary pool for each index.
Repeated exchange recovers all wires that occur in all but one
auxiliary pool. One final pool retains all wires common to the family.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n d q b ℓ : ℕ} {S : Pool n} {P : Fin q → Pool n}

def almostAll (P : Fin q → Pool n) : Pool n :=
  {f | ∃ j, ∀ i, i ≠ j → f ∈ P i}

theorem gather_aux (hp : ∀ i, ∃ c ≤ b, Run (invariantRules n d) ({∅}+{∅}) ({S}+{P i}) c)
    (hl : ∃ c ≤ ℓ, Run (invariantRules n d) {almostAll P} {S} c)
    (m : ℕ) (hm : m+1 ≤ q) :
    ∃ (U : Pool n) (s c : ℕ), (∀ f, (∀ i : Fin q, i.val ≤ m → f ∈ P i) → f ∈ U) ∧
      s+1 = 2*(m+1) ∧ c+ℓ ≤ (m+1)*(b+ℓ) ∧
      Run (invariantRules n d) ((2*(m+1)) • {∅}) (s • {S}+{U}) c := by
  induction m with
  | zero =>
    let i : Fin q := ⟨0,hm⟩
    obtain ⟨c,hc,hr⟩ := hp i
    exact ⟨P i,1,c,fun _ h => h i le_rfl,rfl,by simpa using Nat.add_le_add_right hc ℓ,
      by simpa only [Nat.zero_add,mul_one,two_nsmul,one_nsmul] using hr⟩
  | succ m ih =>
    obtain ⟨U,s,c,hu,hs,hc,hr⟩ := ih (by omega)
    let i : Fin q := ⟨m+1,hm⟩
    obtain ⟨e,he,hr'⟩ := hp i
    obtain ⟨g,hg,hh⟩ := hl
    have hw : almostAll P ⊆ U ∪ P i := by
      rintro f ⟨j,hj⟩
      by_cases h : i = j
      · apply Or.inl
        apply hu
        intro k hk
        exact hj k (by rw [← h]; intro he; rw [he] at hk; exact Nat.not_succ_le_self _ hk)
      exact Or.inr (hj i h)
    have ht := (visible_run d (exchange_run U (P i))).trans
      (((visible_run d (discard_run hw)).trans hh).right _)
    refine ⟨U ∩ P i,s+2,(c+e)+(0+(0+g)),?_,by omega,?_,?_⟩
    · exact fun f hf => ⟨hu f (fun j hj => hf j (by omega)),hf i le_rfl⟩
    · rw [Nat.succ_mul (m+1)]
      omega
    have h₀ := hr.add hr'
    rw [show s • ({S} : Multiset (Pool n))+{U}+({S}+{P i}) =
        (s • {S}+{S})+({U}+{P i}) by ac_rfl] at h₀
    rw [Nat.mul_succ 2 (m+1),add_nsmul,two_nsmul,
      show s+2 = s+1+1 by rfl,succ_nsmul ({S} : Multiset (Pool n)),
      succ_nsmul ({S} : Multiset (Pool n)),add_assoc _ ({S} : Multiset (Pool n)) {U ∩ P i}]
    exact h₀.trans (ht.left _)

def common (P : Fin q → Pool n) : Pool n := {f | ∀ i, f ∈ P i}

theorem gather_bound {m t : ℕ} (hm : 0 < m) (hq : m ≤ q)
    (hp : ∀ i, ∃ c ≤ b, Run (invariantRules n d) ({∅}+{∅}) ({S}+{P i}) c)
    (hl : ∃ c ≤ ℓ, Run (invariantRules n d) {almostAll P} {S} c)
    (hf : ∃ c ≤ t, Run (invariantRules n d) {common P} {S} c) :
    invariantCost d S (2*m)+ℓ ≤ m*(b+ℓ)+t := by
  obtain ⟨U,s,c,hw,hs,hc,hr⟩ := gather_aux hp hl (m-1) (by omega)
  rw [Nat.sub_add_cancel hm] at hs hc hr
  obtain ⟨e,he,hf⟩ := hf
  have hsub : common P ⊆ U := fun f h => hw f (fun i _ => h i)
  have ht := (visible_run d (discard_run hsub)).trans hf
  have hu : invariantCost d S (2*m) ≤ c + (0+e) := by
    apply cost_le
    rw [show (2*m) • ({S} : Multiset (Pool n)) = s • {S}+{S} by rw [← hs,succ_nsmul]]
    exact hr.trans (ht.left _)
  omega

end QGCT.Gap.Slices
