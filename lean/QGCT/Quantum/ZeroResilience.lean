module

public import QGCT.Quantum.ComponentBound

/-!
# Resilience preserved under arbitrary deletions

If fixing any subset of E to false still permits k arbitrary further
fixes, repeatedly delete a variable with two distinct consuming gates.
Propagation saves two gates on every deletion. In the remaining circuit
the component bound pays for the variables with one consuming gate.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics (mix)
open QGCT.Quantum.Elimination (pin Constant)

namespace QGCT.Quantum

variable {n k : ℕ} {E : Finset (Fin n)} {f : BooleanFunction n}
  {C : Circuit signature n 1} {i : Fin n}

/-- Resilience after fixing an arbitrary subset of the protected inputs
to zero. Additional fixes can set either value on any other inputs. -/
def ZeroResilient (f : BooleanFunction n) (E : Finset (Fin n)) (k : ℕ) : Prop :=
  ∀ U ⊆ E, Resilient (Elimination.restrict f U (fun _ => false)) (E \ U) k

namespace ZeroResilient

lemma resilient (hf : ZeroResilient f E k) : Resilient f E k := by
  have h := hf ∅ (empty_subset _)
  have h' : Elimination.restrict f ∅ (fun _ => false) = f := by
    funext x
    unfold Elimination.restrict
    apply congrArg
    ext j
    simp [mix]
  simpa only [h', sdiff_empty] using h

lemma erase (hf : ZeroResilient f E k) (hi : i ∈ E) : ZeroResilient (pin i false f) (E.erase i) k := by
  intro U hu
  have hU : insert i U ⊆ E := insert_subset hi (hu.trans (erase_subset _ _))
  have heq : Elimination.restrict (pin i false f) U (fun _ => false) =
      Elimination.restrict f (insert i U) (fun _ => false) := by
    funext x
    unfold Elimination.restrict pin
    apply congrArg
    funext j
    by_cases hj : j = i
    · subst j; simp [mix]
    simp [mix, hj]
  have hset : E.erase i \ U = E \ insert i U := by
    ext j
    simp
    tauto
  rw [heq, hset]
  exact hf _ hU

lemma delete (hc : C.Computes interpretation (single f)) (hf : ZeroResilient f E k)
    (he : 1 < E.card) (hi : i ∈ E) (p q : C.Slot)
    (hp : C.slotWire p = .input i) (hq : C.slotWire q = .input i) (hne : p.1 ≠ q.1) :
    complexity interpretation (single (pin i false f)) + 2 ≤ C.size := by
  have hv : ¬Constant (pin i false f) :=
    Elimination.varies (hf.erase hi).resilient (by rw [card_erase_of_mem hi]; omega)
  have ht : ∀ g ∈ ({p.1, q.1} : Finset (Fin C.size)), Elimination.free C i false g := by
    intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · refine ⟨p.2, ?_⟩
      change Constant (Elimination.value C i false (C.slotWire p))
      rw [hp]
      exact Elimination.fixed_input _ _ _
    · rw [mem_singleton.mp hg]
      refine ⟨q.2, ?_⟩
      change Constant (Elimination.value C i false (C.slotWire q))
      rw [hq]
      exact Elimination.fixed_input _ _ _
  simpa only [card_pair hne] using Elimination.complexity_pin_le hc hv _ ht

/-- Arbitrary sharing and depth. The coefficient of the protected
input count approaches two as k increases. -/
theorem complexity_bound (hf : ZeroResilient f E k) (hk : 1 ≤ k) :
    (k+1) * (2 * E.card) ≤ (k+1) * (complexity interpretation (single f) + 2) + E.card := by
  induction E using Finset.strongInductionOn generalizing f with
  | _ E ih =>
    by_cases he : 1 < E.card
    · obtain ⟨C, hc, hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
      rw [← hs]
      by_cases hu : ∀ i ∈ E, ∀ p q : C.Slot,
          C.slotWire p = .input i → C.slotWire q = .input i → p.1 = q.1
      · obtain ⟨R⟩ := Components.readers_exist hc (hf.resilient.mono hk) he hu
        exact (Components.Readers.size_bound hc hf.resilient hk he R).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
      push Not at hu
      obtain ⟨i, hi, p, q, hp, hq, hne⟩ := hu
      have hd := delete hc hf he hi p q hp hq hne
      have hr := ih (E.erase i) (erase_ssubset hi) (hf.erase hi)
      have hcard : E.card = (E.erase i).card + 1 := by rw [card_erase_of_mem hi]; omega
      have hle := Nat.mul_le_mul_left (k+1) hd
      rw [hcard, Nat.mul_add 2, Nat.mul_one, Nat.mul_add,
        Nat.mul_add (k+1) C.size 2]
      omega
    exact (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_add_right _ _)

end ZeroResilient
end QGCT.Quantum
