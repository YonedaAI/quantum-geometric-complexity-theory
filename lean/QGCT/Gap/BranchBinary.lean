module

public import QGCT.Gap.LocalParity

/-!
# Isolating the binary gates in a simultaneous computation

Replay the same exchanges with two different cost schedules. One
charges only AND and OR, the other charges only NOT. The original
cost dominates the sum of the two optimal costs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Branch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n c N : ℕ} {S T : Pool n}

def binary : Op → ℕ
  | .and | .or => 1
  | _ => 0

abbrev binRules (n : ℕ) := weightedRules binary n

def binCost (S : Pool n) (N : ℕ) := Batch.cost (binRules n) ∅ S N

theorem bin_spec (S : Pool n) (N : ℕ) :
    Run (binRules n) (N • {∅}) (N • {S}) (binCost S N) :=
  cost_spec (weighted_access binary n) S N

theorem decompose {A B : Multiset (Pool n)} (h : Run (rules n) A B c) :
    ∃ a b, Run (binRules n) A B a ∧ Run (inversionRules n) A B b ∧ a+b ≤ c := by
  induction h with
  | refl => exact ⟨_,_,.refl _,.refl _,le_rfl⟩
  | cons m hm Z _ ih =>
    obtain ⟨a,b,ha,hb,hc⟩ := ih
    suffices ∃ l r, Run (binRules n) m.take m.give l ∧
        Run (inversionRules n) m.take m.give r ∧ l+r ≤ m.cost by
      obtain ⟨l,r,hl,hr,he⟩ := this
      exact ⟨_,_,((hl.right Z).trans ha),((hr.right Z).trans hb),by omega⟩
    rcases (mem_rules _).mp hm with rfl | ⟨U,V,hv,rfl⟩ | ⟨U,V,rfl⟩ | ⟨U,o,v,hv,rfl⟩
    · exact ⟨_,_,weighted_seed_run _ _,weighted_seed_run _ _,le_rfl⟩
    · exact ⟨_,_,weighted_discard_run _ hv,weighted_discard_run _ hv,le_rfl⟩
    · exact ⟨_,_,weighted_exchange_run _ _ _,weighted_exchange_run _ _ _,le_rfl⟩
    exact ⟨_,_,weighted_gate_run _ _ _ _ hv,weighted_gate_run _ _ _ _ hv,by change _ ≤ 1; cases o <;> simp [binary]⟩

theorem combined (S : Pool n) (N : ℕ) :
    binCost S N + inversionCost S N ≤ batchCost S N := by
  obtain ⟨_,_,ha,hb,hc⟩ := decompose (produces_iff.mp (batchCost_spec S N))
  exact (Nat.add_le_add (cost_le ha) (cost_le hb)).trans hc

theorem bin_free (S : Pool n) (a : Bool) :
    Run (binRules n) {S} {insert (fun _ => a) S} 0 :=
  weighted_gate_run binary S (.const a) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

theorem bin_neg {f : BooleanFunction n} (h : f ∈ S) :
    Run (binRules n) {S} {insert (fun x => !(f x)) S} 0 :=
  weighted_gate_run binary S .not (fun _ => f) (fun _ => h)

theorem bin_follow (h : Run (binRules n) {S} {T} 0) (N : ℕ) :
    binCost T N ≤ binCost S N := by
  simpa only [binCost,Nat.mul_zero,Nat.add_zero] using cost_le ((bin_spec S N).trans (h.smul N))

theorem bin_neg_le (f : BooleanFunction n) (N : ℕ) :
    binCost {f} N ≤ binCost {fun x => !(f x)} N := by
  have hs : {f} ⊆ insert (fun x => !(!(f x))) ({fun x => !(f x)} : Pool n) := by simp
  exact bin_follow ((bin_neg (Set.mem_singleton (fun x => !(f x)))).trans
    (weighted_discard_run _ hs)) N

end QGCT.Gap.Slices.Branch
