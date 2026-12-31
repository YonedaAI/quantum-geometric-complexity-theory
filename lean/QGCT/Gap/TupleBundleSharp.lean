module

public import QGCT.Gap.TupleBundleLast

/-!
# Sharp dependence on the number of labels in a mixed gate

The unmixed optimum is C(f)+3k. A literal shared program
using only one mixed gate achieves the unrestricted optimum
C(f)+2k+1. Thus the label factor in the tradeoff cannot be
replaced by any sublinear function, even for distinct paid
output columns.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Bundle

open PairTests.Isolation (Static nonstatic_values)
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin d → BooleanFunction n} {π : Fin k → Fin d}
  {i j : Fin k} {l : Fin d}


namespace Single

open Probe

variable {f : BooleanFunction n}
  {U : Pool (n+k+(k+1))} {I : Finset (Fin k)} {g : ℕ}


theorem pad_le (f : BooleanFunction n) (k : ℕ) : poolCost {f ∘ trim n k} ≤ poolCost {f} := by
  have h := Voting.batch_substitution (trim n k) {f} 1
  have hs : Voting.coordinates (trim n k) ⊆ inputs _ := projections (Fin.castAdd k)
  rwa [Set.image_singleton,batch_inputs hs,zero_add,batchCost_one,batchCost_one] at h

theorem limited (f : BooleanFunction n) (hk : 0 < k) :
    Limited (combined f k) {mux (fan f k)} (poolCost {f ∘ trim n k} + 2*k+1) := by
  let z := combined f k
  let a := bucket n (univ : Finset (Fin k))
  let b := lift k (f ∘ trim n k)
  let U := insert a (base f k)
  let V := insert z U
  let w := fun i : Fin 2 => if i.val = 0 then a else b
  have hw (i) : w i ∈ U := by
    unfold w
    split
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ (Or.inr (Or.inr ⟨_,Set.mem_singleton _,rfl⟩))
  have hh := prepare f (univ : Finset (Fin k)) ⟨⟨0,hk⟩,mem_univ _⟩
  rw [card_univ,Fintype.card_fin] at hh
  have h₁ := (allowed z hh).extend (o:=.and) (w:=w) hw rfl (fun _ => rfl)
  let y := fun x : BitString (n+k+(k+1)) => x (Fin.natAdd (n+k) 0)
  let u := fun i : Fin 2 => if i.val = 0 then y else z
  have hu (i) : u i ∈ V := by
    unfold u
    split
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr (Or.inl ⟨_,rfl⟩)))
    exact Set.mem_insert _ _
  have h₂ := h₁.extend (o:=.or) (w:=u) hu (final_gate _ _)
    (fun h => (final_unmixed (Set.mem_insert _ _) h).elim)
  rw [show poolCost {f ∘ trim n k}+k+(k-1)+1 = poolCost {f ∘ trim n k}+2*k by omega] at h₂
  obtain ⟨p,hp,hs⟩ := h₂
  exact ⟨p,Set.singleton_subset_iff.mpr (hp (Set.mem_insert _ _)),hs⟩

theorem optimal_limited (hf : ¬ Static f) (hk : 0 < k) :
    Limited (combined f k) {mux (fan f k)} (poolCost {mux (fan f k)}) := by
  have hh := limited f hk
  have h₁ : poolCost {mux (fan f k)} ≤ poolCost {f ∘ trim n k}+2*k+1 := by
    obtain ⟨p,hp,_⟩ := hh
    exact poolCost_le p hp
  have h₂ : poolCost {f ∘ trim n k}+2*k+1 ≤ poolCost {mux (fan f k)} := by
    rw [cost hf hk]
    exact Nat.add_le_add_right (Nat.add_le_add_right (pad_le _ _) _) _
  rwa [le_antisymm h₁ h₂]

theorem sharp (hf : ¬ Static f) (hk : 2 ≤ k) :
    ∃ p : Program signature (n+k+(k+1)) (poolCost {f}+2*k+1),
      mux (fan f k) ∈ available interpretation p ∧ sites p = {combined f k} ∧
      k-1 ≤ width p ∧ k-1 ≤ debit p := by
  have hk' : 0 < k := by omega
  have hh := optimal_limited hf hk'
  rw [cost hf hk'] at hh
  obtain ⟨p,hp,hs⟩ := hh
  have hr := Set.singleton_subset_iff.mp hp
  have hv : ∀ i, ¬ Static (fan f k i) := nonconstant (common_nonconstant hf) (one k)
  have he := program_lower hv hr
  rw [(span hf hk').ordinary] at he
  have hb := site_bound p
  have hne : (sites p).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.ncard_empty,mul_zero] at hb
    omega
  have heq : sites p = {combined f k} := by
    obtain ⟨x,hx⟩ := hne
    have : x = combined f k := hs hx
    exact Set.Subset.antisymm hs (Set.singleton_subset_iff.mpr (this ▸ hx))
  rw [heq,Set.ncard_singleton,mul_one] at hb
  exact ⟨p,hr,heq,by omega,by omega⟩

end Single

end Bundle

end QGCT.Gap.Tuple