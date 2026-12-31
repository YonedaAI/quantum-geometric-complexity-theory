module

public import QGCT.Gap.LibraryPrice
public import QGCT.Batch.Derivation

/-!
# Removing wires that cannot be built inside the library

Saturate a price on pools meeting the removed part. A gate first
leaving the reduced library already left the old one, so its gate
inequality survives.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

def cap (U : Pool n) (b : ℕ) (p : Pool n → ℕ) (S : Pool n) :=
  if S ⊆ U then min b (p S) else b

theorem cap_le {p : Pool n → ℕ} : cap U b p S ≤ b := by unfold cap; split <;> omega

theorem cap_out {p : Pool n → ℕ} (he : ¬S ⊆ U) : cap U b p S = b := ite_eq_right he

theorem cap_in {p : Pool n → ℕ} (he : S ⊆ U) : cap U b p S = min b (p S) := ite_eq_left he

theorem cap_mono {p : Pool n → ℕ} (h : Monotone p) :
    Monotone (cap U b p) := by
  intro S T he
  by_cases ht : T ⊆ U
  · simp only [cap,ite_eq_left (he.trans ht),ite_eq_left ht]
    exact min_le_min le_rfl (h he)
  rw [cap_out ht]
  exact cap_le

theorem cap_square (p : SubmodPrice n b) (S T U : Pool n) (c : ℕ) :
    cap U c p.value (S ∪ T) + cap U c p.value (S ∩ T) ≤
      cap U c p.value S + cap U c p.value T := by
  by_cases hs : S ⊆ U
  · by_cases ht : T ⊆ U
    · simp only [cap,ite_eq_left hs,ite_eq_left ht,ite_eq_left (Set.union_subset hs ht),
        ite_eq_left (Set.inter_subset_left.trans (show S ⊆ U from hs) : S ∩ T ⊆ U)]
      rw [Nat.add_comm (min _ (p.value (S ∪ T)))]
      exact Balance.cap_square (p.mono Set.inter_subset_left) (p.mono Set.inter_subset_right)
        (by rw [add_comm]; exact p.submod S T)
    rw [cap_out ht,add_comm _ c]
    exact Nat.add_le_add cap_le (cap_mono p.mono Set.inter_subset_left)
  rw [cap_out hs]
  exact Nat.add_le_add cap_le (cap_mono p.mono Set.inter_subset_right)

def Guard.trim (h : Guard U s) (hi : Cslib.Circuits.inputs n ⊆ V) (hv : ClosedUnder U V) : Guard V s where
  budget := h.budget
  positive := h.positive
  price := {
    value := cap V (s*h.budget) h.price.value
    mono := cap_mono h.price.mono
    free := by simp [cap,hi,h.price.free]
    submod S T := cap_square _ _ _ _ _
    step S o v he := by
      by_cases hs : S ⊆ V
      · by_cases ho : applyGate o v ∈ V
        · rw [cap_in hs,cap_in (Set.insert_subset ho hs)]
          have hp := h.price.step S o v he
          omega
        have hx : applyGate o v ∉ U := fun hh => ho (hv o v hh (fun i => hs (he i)))
        have hp := (h.high _ hx).trans ((h.price.mono
          (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))).trans (h.price.step S o v he))
        rw [cap_in hs]
        exact cap_le.trans (by omega)
      rw [cap_out hs]
      exact cap_le.trans (Nat.le_add_right _ _)
  }
  high f hf := by simp [cap,hf]

def core (U : Pool n) : Pool n := {f | Derives ∅ U f}

theorem core_inputs (U : Pool n) : inputs n ⊆ core U :=
  fun _ hi => Derives.input hi

theorem core_subset (hu : inputs n ⊆ U) : core U ⊆ U :=
  fun _ hf => hf U hu (Set.empty_subset _) (fun _ _ h _ => h)

theorem core_closed (U : Pool n) : ClosedUnder U (core U) :=
  fun o v h hv => Derives.gate o v h hv

theorem core_idem (U : Pool n) : core (core U) = core U := by
  apply Set.Subset.antisymm (core_subset (core_inputs U))
  intro f hf
  apply hf _ (core_inputs _) (Set.empty_subset _)
  intro o v ho hv
  have hh : applyGate o v ∈ core U :=
    core_closed _ o v ho (fun i => core_subset (core_inputs U) (hv i))
  exact core_closed _ o v hh hv

structure Ready (U : Pool n) (s : ℕ) extends Guard U s where
  generated : core U = U

theorem small_ready (n : ℕ) (hs : 0 < s) :
    ∃ U : Pool n, Nonempty (Ready U s) ∧ Nat.card U ≤ 2^Voting.classExponent n s := by
  obtain ⟨U,⟨h⟩,hc⟩ := small_guard n s
  have hu := core_subset (h.inputs hs)
  exact ⟨core U,⟨⟨h.trim (core_inputs _) (core_closed _),core_idem U⟩⟩,
    (Nat.card_le_card_of_injective _ (Set.inclusion_injective hu)).trans hc⟩

end QGCT.Gap.Library
