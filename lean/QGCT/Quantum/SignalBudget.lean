module

public import QGCT.Quantum.IndependentSignals
import Mathlib.Tactic.Linarith

/-!
# Charging distinct signals at gate inputs

Special gates already use a mandatory input outside the charged family.
They have room for one further signal at a low rate. At other gates a
single signal pays the full rate or two pay half each. A signal below
budget reaches few special gates, and at most one other gate. If this
other gate exists, a second charged signal can force its output.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Components

variable {n l : ℕ} {C : Circuit signature n 1}

def readers (C : Circuit signature n 1) (w : Wire n C.size) :=
  univ.filter fun g => w ∈ args C g

lemma arg_forces {g : Fin C.size} {w : Wire n C.size} (hw : w ∈ args C g) :
    ∃ b, ∀ x y, traceAt C x w = b → traceAt C y w = b →
      traceAt C x (.gate g) = traceAt C y (.gate g) := by
  obtain ⟨a,_,ha⟩ := mem_image.mp hw
  obtain ⟨b,c,h⟩ := Elimination.force_gate (C.program.lines g).op a
  have hf (x) (hx : traceAt C x w = b) : traceAt C x (.gate g) = c := by
    unfold traceAt
    rw [C.program.trace_gate]
    apply h
    rw [ha]
    exact hx
  exact ⟨b,fun x y hx hy => (hf x hx).trans (hf y hy).symm⟩

structure Budget (C : Circuit signature n 1) where
  signals : Finset (Wire n C.size)
  special : Finset (Fin C.size)
  used : ∀ g ∈ special, ∃ w ∈ args C g, w ∉ signals

namespace Budget

variable (B : Budget C)

def price (l : ℕ) (g : Fin C.size) :=
  if g ∈ B.special then 1 else if (B.signals ∩ args C g).card ≤ 1 then 2*l else l

def cost (l : ℕ) (w : Wire n C.size) := ∑ g ∈ readers C w, B.price l g

lemma gate_capacity (l : ℕ) (g : Fin C.size) :
    (B.signals ∩ args C g).card * B.price l g ≤ if g ∈ B.special then 1 else 2*l := by
  by_cases hg : g ∈ B.special
  · obtain ⟨w,hw,hn⟩ := B.used g hg
    have hs : B.signals ∩ args C g ⊆ (args C g).erase w := by
      intro v hv
      exact mem_erase.mpr ⟨fun h => hn (h ▸ (mem_inter.mp hv).1),(mem_inter.mp hv).2⟩
    have h := card_le_card hs
    rw [card_erase_of_mem hw] at h
    rw [price,ite_eq_left hg,ite_eq_left hg,mul_one]
    have := card_args C g
    omega
  rw [price,ite_eq_right hg,ite_eq_right hg]
  split
  · simpa using Nat.mul_le_mul_right (2*l) (by assumption : (B.signals ∩ args C g).card ≤ 1)
  · exact Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans (card_args C g))

theorem total (l : ℕ) :
    ∑ w ∈ B.signals, B.cost l w ≤ B.special.card + B.specialᶜ.card * (2*l) := by
  have h (g : Fin C.size) :
      (∑ w ∈ B.signals, if w ∈ args C g then B.price l g else 0) ≤
        if g ∈ B.special then 1 else 2*l := by
    rw [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul]
    exact B.gate_capacity l g
  unfold cost readers
  simp only [sum_filter]
  rw [sum_comm]
  apply (sum_le_sum fun g _ => h g).trans
  rw [← sum_add_sum_compl B.special]
  simp [sum_ite_of_true, sum_ite_of_false]

theorem underpaid (hl : 1 ≤ l) {w : Wire n C.size}
    (hc : B.cost l w < 2*l) :
    (readers C w).card < 2*l ∧
      ∃ (v : Wire n C.size) (b : Bool), ∀ g ∈ readers C w, g ∉ B.special →
        v ∈ B.signals ∧ v ≠ w ∧
          ∀ x y, traceAt C x v = b → traceAt C y v = b →
            traceAt C x (.gate g) = traceAt C y (.gate g) := by
  constructor
  · have hp (g) (_ : g ∈ readers C w) : 1 ≤ B.price l g := by
      unfold price
      split_ifs <;> omega
    exact lt_of_le_of_lt (by simpa [cost] using sum_le_sum hp) hc
  by_cases h : ∃ g ∈ readers C w, g ∉ B.special
  swap
  · exact ⟨w,false,fun g hg ho => (h ⟨g,hg,ho⟩).elim⟩
  obtain ⟨g,hg,ho⟩ := h
  have low : B.price l g < 2*l :=
    lt_of_le_of_lt (single_le_sum (f := B.price l) (fun _ _ => Nat.zero_le _) hg) hc
  rw [price,ite_eq_right ho] at low
  have htwo : 1 < (B.signals ∩ args C g).card := by split at low <;> omega
  obtain ⟨v,hv,hne⟩ := exists_mem_ne htwo w
  obtain ⟨b,hb⟩ := arg_forces (mem_inter.mp hv).2
  refine ⟨v,b,fun u hu hsu => ⟨(mem_inter.mp hv).1,hne,?_⟩⟩
  have he : g = u := by
    by_contra hgu
    have hs : ({g,u} : Finset _) ⊆ readers C w := insert_subset hg (singleton_subset_iff.mpr hu)
    have hle := sum_le_sum_of_subset (f := B.price l) hs
    rw [sum_pair hgu,price,price,ite_eq_right ho,ite_eq_right hsu] at hle
    unfold cost at hc
    split_ifs at hle <;> omega
  subst u
  exact hb

end Budget
end QGCT.Quantum.Components
