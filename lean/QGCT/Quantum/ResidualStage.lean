module

public import QGCT.Quantum.ResidualPurge

/-!
# A bounded stop with few remaining edits

A maximal family of profitable edits is balanced against an
independent family of free positive aliases. Every step preserves
the price of seven operations per pair of assigned coordinates.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

def potential (D : Frame C A π) := D.mass.card + D.live.card

def pressure (D : Frame C A π) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) := D.waste.card + X.card + Y.card

lemma advance_marked (ho : D.standard) (ha : D.aligned) (hk : D.bounded P)
    (hp : D.Bound P) (ht : 2 ≤ P) :
    ∃ X Y, D.sealed P X Y ∧ ∃ F, D.Advances F P P ∧
      D.pressure X Y + 7*F.potential ≤ 7*D.potential + 1 := by
  obtain ⟨X,Y,Z,H,z,h,hs⟩ := D.maximal P
  obtain ⟨F,hF,hf⟩ := h.advance ho ha hk hp ht
  obtain ⟨G,hG,hg⟩ := purge ho ha hk hp
  have ha' := card_le_card hG.active
  have hh := hG.price
  have h₁ := h.work
  have h₂ := h.gain
  have h₃ := card_le_card hF.live
  refine ⟨X,Y,hs,?_⟩
  unfold potential pressure
  by_cases h : F.mass.card+F.live.card ≤ G.mass.card+G.live.card
  · exact ⟨F,hF,by omega⟩
  exact ⟨G,hG,by omega⟩

def nextBound (P : ℕ) := growth P P + P*2

def finalBound : ℕ → ℕ → ℕ
  | 0, P => P
  | k+1, P => finalBound k (nextBound P)

lemma le_finalBound (k P : ℕ) : P ≤ finalBound k P := by
  induction k generalizing P with
  | zero => exact le_rfl
  | succ k ih =>
    rw [finalBound]
    exact le_trans (by unfold nextBound;omega) (ih _)

structure Stage (D F : Frame C A π) (p : ℕ)
    (X : Finset (Fin n)) (Y : Finset (Fin C.size)) : Prop where
  standard : F.standard
  aligned : F.aligned
  bound : F.Bound p
  bounded : F.bounded p
  positive : 2 ≤ p
  price : 2*F.mass.card+7*D.active.card ≤ 2*D.mass.card+7*F.active.card
  maximal : F.sealed p X Y

theorem reach (ho : D.standard) (ha : D.aligned) (hk : D.bounded P)
    (hp : D.Bound P) (ht : 2 ≤ P) (k : ℕ) :
    ∃ F p X Y, D.Stage F p X Y ∧ p ≤ finalBound k P ∧
      k*F.pressure X Y ≤ 7*D.potential + k := by
  induction k generalizing D P with
  | zero =>
    obtain ⟨X,Y,Z,H,z,_,hs⟩ := D.maximal P
    exact ⟨D,P,X,Y,⟨ho,ha,hp,hk,ht,le_rfl,hs⟩,le_rfl,by simp⟩
  | succ k ih =>
    obtain ⟨X,Y,hs,E,hE,he⟩ := advance_marked ho ha hk hp ht
    have he₁ : E.Bound (nextBound P) :=
      fun g => (hE.bound g).trans (Nat.le_add_right _ _)
    have he₂ : E.bounded (nextBound P) :=
      fun g => (hE.bounded g).trans (Nat.le_add_left _ _)
    obtain ⟨F,p,U,V,hf,hle,hq⟩ := ih hE.standard hE.aligned he₂ he₁ (by unfold nextBound;omega)
    by_cases h : D.pressure X Y ≤ F.pressure U V
    · refine ⟨D,P,X,Y,⟨ho,ha,hp,hk,ht,le_rfl,hs⟩,le_finalBound _ _,?_⟩
      have := Nat.mul_le_mul_left k h
      rw [Nat.succ_mul]
      omega
    refine ⟨F,p,U,V,⟨hf.standard,hf.aligned,hf.bound,hf.bounded,hf.positive,?_,hf.maximal⟩,hle,?_⟩
    · have := hE.price
      have := hf.price
      omega
    rw [Nat.succ_mul]
    omega

theorem from_start (A : Finset (Fin n)) (ho : C.outputs 0 = .gate g) (k : ℕ) :
    ∃ F p X Y, (start A g ho).Stage F p X Y ∧ p ≤ finalBound k 2 ∧
      k*F.pressure X Y ≤ 14*C.size+k := by
  let D := start A g ho
  have ha : D.aligned := fun _ => empty_subset _
  have hp : D.Bound 2 := fun _ => by simp [D,start,ofChart,Guard.initial]
  have hk : D.bounded 2 := bounded_ofChart _ _
  have h : D.potential ≤ 2*C.size := by
    have := card_le_card D.mass_live
    have := D.live_le
    unfold potential
    omega
  obtain ⟨F,p,X,Y,hs,hle,hu⟩ := reach (start_standard ho) ha hk hp (by decide) k
  change k*F.pressure X Y ≤ 7*D.potential+k at hu
  exact ⟨F,p,X,Y,hs,hle,by omega⟩

end Frame

end QGCT.Quantum.Residual
