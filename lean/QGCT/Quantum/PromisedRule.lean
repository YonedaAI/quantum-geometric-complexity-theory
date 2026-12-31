module

public import QGCT.Quantum.PortsRatio

/-!
# Local explanations on promised inputs

Each explanation is a constant or an earlier wire on a subcube of at
most six pins, intersected with an arbitrary promise. The compilation
below enforces these explanations on the whole of each subcube while
preserving all gate values on the promise.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Promised

variable {n s : ℕ} {C : Circuit signature n 1} {H : Finset (Fin C.size)}
  {z x : BitString n} {T : Finset (Fin n)} {g : Fin C.size}
  {P : BitString n → Prop}

def Resolved (C : Circuit signature n 1) (P : BitString n → Prop)
    (z : BitString n) (T : Finset (Fin n)) (g : Fin C.size) :=
  ∃ Q ⊆ T, Q.card ≤ 6 ∧
    ((∃ b, ∀ x, P x → Scope.Fixed x z Q → traceAt C x (.gate g) = b) ∨
      ∃ w : Wire n C.size, w.rank ≤ g.val ∧
        ∀ x, P x → Scope.Fixed x z Q → traceAt C x (.gate g) = traceAt C x w)

lemma weaken (P : BitString n → Prop) (hs : Localize.Simple C z T g) :
    Resolved C P z T g := by
  obtain ⟨Q,hQ,hc,he⟩ := hs
  refine ⟨Q,hQ,hc,?_⟩
  rcases he with ⟨b,hb⟩ | ⟨w,hw,hv⟩
  · exact Or.inl ⟨b,fun x _ => hb x⟩
  exact Or.inr ⟨w,hw,fun x _ => hv x⟩

abbrev Target (n s : ℕ) := Bool ⊕ Wire n s

def targetValue (v : Wire n s → Bool) : Target n s → Bool
  | .inl b => b
  | .inr w => v w

structure Plan (C : Circuit signature n 1) (H : Finset (Fin C.size))
    (z : BitString n) (T : Finset (Fin n)) where
  dummy : Fin n
  pins : Fin C.size → Finset (Fin n)
  sub : ∀ g, pins g ⊆ T
  small : ∀ g, (pins g).card ≤ 6
  target : Fin C.size → Target n C.size
  legal : ∀ g w, target g = .inr w → w.rank ≤ g.val

def Plan.Valid (D : Plan C H z T) (P : BitString n → Prop) :=
  ∀ g ∉ H, ∀ x, P x → Scope.Fixed x z (D.pins g) →
    traceAt C x (.gate g) = targetValue (traceAt C x) (D.target g)

theorem plan (i : Fin n) (h : ∀ g ∉ H, Resolved C P z T g) :
    ∃ D : Plan C H z T, D.Valid P := by
  have hx (g : Fin C.size) : ∃ Q ⊆ T, Q.card ≤ 6 ∧
      ∃ t : Target n C.size, (∀ w, t = .inr w → w.rank ≤ g.val) ∧
        (g ∉ H → ∀ x, P x → Scope.Fixed x z Q →
          traceAt C x (.gate g) = targetValue (traceAt C x) t) := by
    by_cases hg : g ∈ H
    · exact ⟨∅,empty_subset _,Nat.zero_le _,.inl false,by simp,fun hn => (hn hg).elim⟩
    obtain ⟨Q,hQ,hc,he⟩ := h g hg
    refine ⟨Q,hQ,hc,?_⟩
    rcases he with ⟨b,hb⟩ | ⟨w,hw,hv⟩
    · exact ⟨.inl b,by simp,fun _ => hb⟩
    exact ⟨.inr w,fun u hu => (Sum.inr.inj hu) ▸ hw,fun _ => hv⟩
  choose Q hQ hc t ht he using hx
  exact ⟨⟨i,Q,hQ,hc,t,ht⟩,he⟩

def test (z x : BitString n) : Option (Fin n) → Bool
  | none => true
  | some i => decide (x i = z i)

namespace Plan

variable (D : Plan C H z T)

def pick (g : Fin C.size) (j : Fin 6) := (D.pins g).toList[j.val]?

lemma all_iff (x : BitString n) (g : Fin C.size) :
    (∀ j : Fin 6, test z x (D.pick g j) = true) ↔ Scope.Fixed x z (D.pins g) := by
  constructor
  · intro h i hi
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (Finset.mem_toList.mpr hi)
    have he : j < 6 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).choose
      (by simpa using D.small g)
    have := h ⟨j,he⟩
    simpa only [pick,hj,test,decide_eq_true_eq] using this
  intro h j
  cases e : D.pick g j with
  | none => rfl
  | some i => exact decide_eq_true (h _ (mem_toList.mp (List.mem_of_getElem? e)))

end Plan

end QGCT.Quantum.Promised
