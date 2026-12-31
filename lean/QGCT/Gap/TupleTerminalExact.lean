module

public import QGCT.Gap.TupleTerminalSlots

/-!
# The exact discount law at every finite batch size

If E is any set of required non-input signals, waiving the
charge for gate additions in E subtracts exactly N times the
size of E from the optimum. The execution may still forget
arbitrary signals or use compare-exchanges in any order.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Terminal

variable {E U V W : Pool n} {x y z : BooleanFunction n} {a c : ℕ}
  {A B C : Multiset (Pool n)} {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}


theorem sim_gate (E : Pool n) (hv : ∀ i, v i ∈ S) : Simulates E (gate S o v) := by
  intro A h
  obtain ⟨T,ht,rfl⟩ := unpack h
  let x := applyGate o v
  by_cases hx : x ∈ T
  · have hh := ht.more x
    rw [Set.insert_eq_of_mem hx] at hh
    exact ⟨_,_,one hh,.refl _,Nat.add_le_add_right (Nat.zero_le _) _⟩
  refine ⟨_,_,one (ht.more x),gate_run T o v (fun i => ht.contains (hv i)),?_⟩
  change 1 + bill E {T} ≤ 1 - (bill E {insert x S} - bill E {S}) + bill E {insert x T}
  rw [single,single,single,single]
  by_cases hE : x ∈ E
  · rw [grows hE hx]
    omega
  rw [stable hE,stable hE]
  omega

theorem simulate (E : Pool n) (u : Move (Pool n)) (hu : u ∈ rules n) : Simulates E u := by
  rcases (mem_rules _).mp hu with rfl|⟨S,T,h,rfl⟩|⟨S,T,rfl⟩|⟨S,o,v,hv,rfl⟩
  · exact sim_seed _
  · exact sim_discard _ h
  · exact sim_exchange _ _ _
  exact sim_gate _ hv

theorem realize (h : Run (free E) A B c) (hu : Carries A C) :
    ∃ D d, Carries B D ∧ Run (rules n) C D d ∧ d + bill E C ≤ c + bill E D := by
  induction h generalizing C with
  | refl => exact ⟨_,_,hu,.refl _,le_rfl⟩
  | cons u hm Z _ ih =>
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hm
    obtain ⟨A',Z',h₁,h₂,rfl⟩ := Multiset.rel_add_left.mp hu
    obtain ⟨B',r,h₃,h₄,h₅⟩ := simulate E u hu' h₁
    obtain ⟨D,d,hD,hr,he⟩ := ih (h₃.add h₂)
    refine ⟨D,_,hD,(h₄.right _).trans hr,?_⟩
    rw [add] at he ⊢
    omega

def Helpers (E T : Pool n) (N c : ℕ) := Run (free E) (N • {∅}) (N • {T}) c

theorem Helpers.lower (h : Helpers E T N c) : batchCost T N ≤ c+N*E.ncard := by
  obtain ⟨D,d,hD,hr,he⟩ := realize h (start n N)
  have hh := ((seed_run n).smul N).trans (hr.trans (trim hD))
  rw [mul_zero,add_zero,zero_add] at hh
  have h₁ := batchCost_le (produces_iff.mpr hh)
  have h₂ : bill E D ≤ N*E.ncard := by simpa using limit E hD
  omega

theorem optimum (he : Disjoint E (inputs n)) (ht : E ⊆ T) (N : ℕ) :
    ∃ d, IsLeast {c | Helpers E T N c} d ∧ batchCost T N = d + N*E.ncard := by
  obtain ⟨d,hd,hh⟩ := release he (produces_iff.mp (batchCost_spec T N))
  rw [copies,copies,exact_count ht,show count E ∅ = 0 by simp [count],mul_zero,add_zero] at hh
  change Helpers E T N d at hd
  refine ⟨d,⟨hd,?_⟩,le_antisymm hd.lower hh⟩
  intro c hc
  exact Nat.le_of_add_le_add_right (hh.trans (Helpers.lower hc))

theorem exact_batch (he : Disjoint E (inputs n)) (ht : E ⊆ T) (N c : ℕ) :
    batchCost T N ≤ c + N*E.ncard ↔ ∃ d ≤ c, Helpers E T N d := by
  obtain ⟨d,hd,h⟩ := optimum he ht N
  constructor
  · intro hh
    exact ⟨d,Nat.le_of_add_le_add_right (h.ge.trans hh),hd.1⟩
  rintro ⟨r,hr,hh⟩
  exact hh.lower.trans (Nat.add_le_add_right hr _)

theorem exact_single (he : Disjoint E (inputs n)) (ht : E ⊆ T) (c : ℕ) :
    poolCost T ≤ c + E.ncard ↔ ∃ d ≤ c, Helpers E T 1 d := by
  simpa only [batchCost_one,one_mul] using exact_batch he ht 1 c

end Terminal

end QGCT.Gap.Tuple