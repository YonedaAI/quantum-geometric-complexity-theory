module

public import QGCT.Quantum.GateMasks

/-!
# Charging argument slots according to their source and destination

Each gate absorbs six units. A primary variable with only one use
contributes all ten units at once. When the wire carrying a variable
branches into two uses, consumers with a single-use primary input pay
only two units. In that case the other consumer can afford four.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Unbranched

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)} {f : BooleanFunction n}
  {w : Wire n C.size}

open Classical in
def demand (C : Circuit signature n 1) (E : Finset (Fin n)) (w : Wire n C.size) : ℕ :=
  if Carries C E w then 6 else if Easy C w 2 then 4 else if Easy C w 3 then 3 else 2

def rawPrice (C : Circuit signature n 1) (E : Finset (Fin n)) (i : Fin n) : ℕ :=
  if i ∈ E ∧ uses C (.input i) = 1 then 10 else 5

open Classical in
def branchPrice (C : Circuit signature n 1) (p : C.Slot) : ℕ :=
  if Target C p then 2 else if ∃ j, Direct C p j then 3 else 4

open Classical in
def gatePrice (C : Circuit signature n 1) (E : Finset (Fin n)) (p : C.Slot)
    (g : Fin C.size) : ℕ :=
  if uses C (.gate g) = 1 then demand C E (.gate g)
  else if uses C (.gate g) = 2 ∧ Carries C E (.gate g) then branchPrice C p else 2

def price (C : Circuit signature n 1) (E : Finset (Fin n)) (p : C.Slot) : ℕ :=
  Wire.elim (rawPrice C E) (gatePrice C E p) (C.slotWire p)

lemma demand_bounds (C : Circuit signature n 1) (E : Finset (Fin n)) (w : Wire n C.size) :
    2 ≤ demand C E w ∧ demand C E w ≤ 6 := by
  unfold demand
  split_ifs <;> decide

lemma single_demand {p : C.Slot} (hp : C.slotWire p = w) (hs : singleUse C E w) :
    demand C E (.gate p.1) = 6 := by
  rw [demand, ite_eq_left (hs.1.step hs.2 hp)]

lemma easy_demand {E : Finset (Fin n)} (he : Easy C w 2) : 4 ≤ demand C E w := by
  rw [demand, ite_eq_left he]
  split <;> decide

lemma step_demand {E : Finset (Fin n)} (he : Easy C w 3) : 3 ≤ demand C E w := by
  rw [demand, ite_eq_left he]
  split_ifs <;> decide

lemma price_input {p : C.Slot} {i : Fin n} (h : C.slotWire p = .input i) :
    price C E p = rawPrice C E i := by rw [price, h, Wire.elim_input]

lemma price_gate {p : C.Slot} {g : Fin C.size} (h : C.slotWire p = .gate g) :
    price C E p = gatePrice C E p g := by rw [price, h, Wire.elim_gate]

lemma gate_bounds (C : Circuit signature n 1) (E : Finset (Fin n)) (p : C.Slot)
    (g : Fin C.size) : 2 ≤ gatePrice C E p g ∧ gatePrice C E p g ≤ 6 := by
  unfold gatePrice branchPrice
  split
  · exact demand_bounds _ _ _
  · split_ifs <;> decide

lemma ordinary_bound {g : Fin C.size} (p : C.Slot) (h : ¬singleUse C E (.gate g)) :
    gatePrice C E p g ≤ 4 := by
  unfold gatePrice branchPrice
  split
  · have h' : ¬Carries C E (.gate g) := fun hw => h ⟨hw, by assumption⟩
    rw [demand, ite_eq_right h']
    split_ifs <;> decide
  · split_ifs <;> decide

lemma paired_bound {g : Fin C.size} {p : C.Slot} {j : Fin n}
    (hd : Direct C p j) (h : ¬singleUse C E (.gate g)) (he : ¬Easy C (.gate g) 2) :
    gatePrice C E p g ≤ 3 := by
  unfold gatePrice
  split
  · have h' : ¬Carries C E (.gate g) := fun hw => h ⟨hw, by assumption⟩
    rw [demand, ite_eq_right h', ite_eq_right he]
    split <;> decide
  · rw [branchPrice, ite_eq_left (show ∃ i, Direct C p i from ⟨j, hd⟩)]
    split_ifs <;> decide

lemma target_bound {g : Fin C.size} {p : C.Slot}
    (ht : Target C p) (h : ¬singleUse C E (.gate g)) (he : ¬Easy C (.gate g) 3) :
    gatePrice C E p g ≤ 2 := by
  unfold gatePrice
  split
  · have h' : ¬Carries C E (.gate g) := fun hw => h ⟨hw, by assumption⟩
    have he' : ¬Easy C (.gate g) 2 := fun hw => he (Controls.mono hw (by decide) le_rfl)
    rw [demand, ite_eq_right h', ite_eq_right he', ite_eq_right he]
  · rw [branchPrice, ite_eq_left ht]
    split <;> decide

section Local

variable (g : Fin C.size) (a b : Fin (signature.Arity (C.program.lines g).op))

lemma one_slot_price :
    price C E ⟨g, a⟩ ≤ 6 + demand C E (.gate g) := by
  cases ha : (C.program.lines g).wires a with
  | input i =>
    rw [price_input (p := ⟨g, a⟩) ha, rawPrice]
    split
    · rename_i h
      have hs : singleUse C E (.input i) := ⟨carries_input C h.1, h.2⟩
      rw [single_demand (p := ⟨g, a⟩) ha hs]
      decide
    · omega
  | gate k =>
    rw [price_gate (p := ⟨g, a⟩) ha]
    exact (gate_bounds _ _ _ _).2.trans (Nat.le_add_right _ _)

lemma gate_pair_price {k l : Fin C.size} (ha : (C.program.lines g).wires a = .gate k)
    (hb : (C.program.lines g).wires b = .gate l) :
    price C E ⟨g, a⟩ + price C E ⟨g, b⟩ ≤ 6 + demand C E (.gate g) := by
  rw [price_gate (p := ⟨g, a⟩) ha, price_gate (p := ⟨g, b⟩) hb]
  have hu := (gate_bounds C E ⟨g, a⟩ k).2
  have hv := (gate_bounds C E ⟨g, b⟩ l).2
  by_cases hs : singleUse C E (.gate k)
  · rw [single_demand (p := ⟨g, a⟩) ha hs]; omega
  by_cases ht : singleUse C E (.gate l)
  · rw [single_demand (p := ⟨g, b⟩) hb ht]; omega
  have := (demand_bounds C E (.gate g)).1
  have := ordinary_bound ⟨g, a⟩ hs
  have := ordinary_bound ⟨g, b⟩ ht
  omega

variable (hab : a ≠ b) (hc : C.Computes interpretation (single f)) (hf : Resilient f E 3)

include hab hc hf in
lemma raw_pair_price {i j : Fin n} (ha : (C.program.lines g).wires a = .input i)
    (hb : (C.program.lines g).wires b = .input j) :
    price C E ⟨g, a⟩ + price C E ⟨g, b⟩ ≤ 6 + demand C E (.gate g) := by
  have hna : ¬(i ∈ E ∧ uses C (.input i) = 1) := by
    intro h
    apply no_direct_neighbor hc (hf.mono (by decide)) g a b hab _ _ j hb
    · rw [ha]; exact carries_input _ h.1
    · rw [ha]; exact h.2
  have hnb : ¬(j ∈ E ∧ uses C (.input j) = 1) := by
    intro h
    apply no_direct_neighbor hc (hf.mono (by decide)) g b a hab.symm _ _ i ha
    · rw [hb]; exact carries_input _ h.1
    · rw [hb]; exact h.2
  have := easy_demand (E := E) (easy_pair a b hab ha hb)
  rw [price_input (p := ⟨g, a⟩) ha, price_input (p := ⟨g, b⟩) hb,
    rawPrice, rawPrice, ite_eq_right hna, ite_eq_right hnb]
  omega

include hab hc hf in
lemma mixed_pair_price {i : Fin n} {l : Fin C.size} (ha : (C.program.lines g).wires a = .input i)
    (hb : (C.program.lines g).wires b = .gate l) :
    price C E ⟨g, a⟩ + price C E ⟨g, b⟩ ≤ 6 + demand C E (.gate g) := by
  have hn : ¬singleUse C E (.gate l) := by
    intro h
    apply no_direct_neighbor hc (hf.mono (by decide)) g b a hab.symm _ _ i ha
    · rw [hb]; exact h.1
    · rw [hb]; exact h.2
  have hd : Direct C ⟨g, b⟩ i := ⟨⟨g, a⟩, rfl, ha⟩
  rw [price_input (p := ⟨g, a⟩) ha, price_gate (p := ⟨g, b⟩) hb, rawPrice]
  split
  · rename_i h
    have hs : singleUse C E (.input i) := ⟨carries_input C h.1, h.2⟩
    have ht : Target C ⟨g, b⟩ := ⟨i, hd, h.2⟩
    have he : ¬Easy C (.gate l) 3 := by
      rw [← hb]
      exact no_easy_neighbor hc hf g a b hab h.1 ha h.2
    have := target_bound ht hn he
    rw [single_demand (p := ⟨g, a⟩) ha hs]
    omega
  by_cases he : Easy C (.gate l) 2
  · have hd' := ordinary_bound ⟨g, b⟩ hn
    have := step_demand (E := E) (easy_step a b hab ha (hb.symm ▸ he))
    omega
  have := paired_bound hd hn he
  have := (demand_bounds C E (.gate g)).1
  omega

include hab hc hf in
lemma pair_price :
    price C E ⟨g, a⟩ + price C E ⟨g, b⟩ ≤ 6 + demand C E (.gate g) := by
  cases ha : (C.program.lines g).wires a <;> cases hb : (C.program.lines g).wires b
  · exact raw_pair_price g a b hab hc hf ha hb
  · exact mixed_pair_price g a b hab hc hf ha hb
  · rw [add_comm (price _ _ _)]
    exact mixed_pair_price g b a hab.symm hc hf hb ha
  · exact gate_pair_price g a b ha hb

end Local

lemma sum_small {k cap : ℕ} (hk : k ≤ 2) (v : Fin k → ℕ)
    (h : ∀ a, v a ≤ cap) (hh : ∀ a b, a ≠ b → v a + v b ≤ cap) : (∑ a, v a) ≤ cap := by
  interval_cases k
  · simp
  · rw [Fin.sum_univ_one]; exact h _
  · rw [Fin.sum_univ_two]; exact hh _ _ (by decide)

/-- Every gate absorbs at most six units over its output demand. -/
theorem price_bound (hc : C.Computes interpretation (single f)) (hf : Resilient f E 3)
    (g : Fin C.size) :
    (∑ a, price C E ⟨g, a⟩) ≤ 6 + demand C E (.gate g) :=
  sum_small (arity_le_two _) _ (fun a => one_slot_price g a)
    (fun a b hab => pair_price g a b hab hc hf)

end QGCT.Quantum.Unbranched
