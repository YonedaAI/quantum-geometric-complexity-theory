module

public import QGCT.Quantum.BranchInstall

/-!
# A bounded sequence of four-gate eliminations
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {z : BitString n} {g h : Fin C.size} {p : Wire n C.size}
    {Y Z H : Finset (Fin C.size)} {U V : Finset (Fin C.size)} {W : Finset (Fin C.size)}

open scoped Classical

lemma exhausted.restrict (a : D.exhausted k X Y) (h : P ≤ k) :
    D.exhausted P X Y := by
  intro X' Y' Z' H' W' z' ha
  refine a _ _ _ _ _ z' ⟨ha.active,ha.charged,ha.extra,ha.apart,ha.dead,ha.paid,
    ha.gain,ha.work,ha.out,ha.closes,ha.earlier,?_⟩
  intro g hg
  obtain ⟨R,Q,f,hR,hc,hq,hk,he⟩ := ha.edits _ hg
  exact ⟨R,Q,f,hR,hc.trans (Nat.mul_le_mul_left _ h),hq,hk,he⟩

def branchBound : ℕ → ℕ → ℕ
  | 0, P => P
  | k+1, P => branchBound k (branchNext (8*P))

lemma le_branchNext (P : ℕ) : P ≤ branchNext (8*P) := by
  unfold branchNext
  omega

lemma le_branchBound (k P : ℕ) : P ≤ branchBound k P := by
  induction k generalizing P with
  | zero => exact le_rfl
  | succ k ih => exact le_trans (le_branchNext P) (ih _)

structure Stop (D F : Frame C A π) (p : ℕ)
    (X : Finset (Fin n)) (Y : Finset (Fin C.size)) : Prop where
  standard : F.standard
  aligned : F.aligned
  bound : F.Bound p
  bounded : F.bounded p
  positive : 2 ≤ p
  price : F.mass.card+4*D.active.card ≤ D.mass.card+4*F.active.card
  active : F.active ⊆ D.active
  wide : F.exhausted (8*p) X Y

lemma Stop.maximal {F : Frame C A π} (a : D.Stop F P X Y) : F.exhausted P X Y :=
  a.wide.restrict (by omega)

lemma branch_step (ho : D.standard) (ha : D.aligned) (hk : D.bounded P)
    (hp : D.Bound P) (ht : 2 ≤ P) :
    ∃ X Y, D.exhausted (8*P) X Y ∧ ∃ F : Frame C A π, F.standard ∧ F.aligned ∧
      F.bounded (branchNext (8*P)) ∧ F.Bound (branchNext (8*P)) ∧ F.active ⊆ D.active ∧
      F.mass.card+4*D.active.card ≤ D.mass.card+4*F.active.card ∧
      D.pressure X Y + 7*F.potential ≤ 7*D.potential + 1 := by
  obtain ⟨X,Y,Z,H,W,z,h,hs⟩ := D.maximal_plan (8*P)
  obtain ⟨F,hf₁,hf₂,hf₃,hf₄,hf₅,hf₆,hf₇⟩ := h.install ho ha (fun g => (hk g).trans (by omega))
    (fun g => (hp g).trans (by omega)) (by omega)
  obtain ⟨G,hG,he,hg⟩ := purge_exact ho ha hk hp
  have h₁ := card_le_card hf₅
  have h₂ := card_le_card hG.live
  have h₃ := hG.price
  rw [he] at h₃
  have h₄ := h.gain
  have h₅ := h.work
  have h₆ := card_sdiff_add_card_eq_card h.active
  have h₇ := card_union_le Y W
  refine ⟨X,Y ∪ W,hs,?_⟩
  unfold pressure potential
  by_cases hu : F.mass.card+F.live.card ≤ G.mass.card+G.live.card
  · exact ⟨F,hf₁,hf₂,hf₃,hf₄,hf₆.symm ▸ sdiff_subset,by rw [hf₆];omega,by omega⟩
  have h₈ : growth P P ≤ branchNext (8*P) := by
    have : growth P P ≤ growth (8*P) (2*(8*P)+1) := by
      unfold growth
      exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))
    unfold branchNext canopyNext
    omega
  exact ⟨G,hG.standard,hG.aligned,fun g => (hG.bounded g).trans (by unfold branchNext;omega),
    fun g => (hG.bound g).trans h₈,hG.active,by rw [he];omega,by omega⟩

theorem branchReach (ho : D.standard) (ha : D.aligned) (hk : D.bounded P)
    (hp : D.Bound P) (ht : 2 ≤ P) (k : ℕ) :
    ∃ F p X Y, D.Stop F p X Y ∧ p ≤ branchBound k P ∧
      k*F.pressure X Y ≤ 7*D.potential + k := by
  induction k generalizing D P with
  | zero =>
    obtain ⟨X,Y,Z,H,W,z,_,hs⟩ := D.maximal_plan (8*P)
    exact ⟨D,P,X,Y ∪ W,⟨ho,ha,hp,hk,ht,le_rfl,le_rfl,hs⟩,le_rfl,by simp⟩
  | succ k ih =>
    obtain ⟨X,Y,hs,E,h₁,h₂,h₃,h₄,h₅,hprice,he⟩ := branch_step ho ha hk hp ht
    obtain ⟨F,p,U,V,hf,hle,hq⟩ := ih h₁ h₂ h₃ h₄ (ht.trans (le_branchNext P))
    by_cases h : D.pressure X Y ≤ F.pressure U V
    · refine ⟨D,P,X,Y,⟨ho,ha,hp,hk,ht,le_rfl,le_rfl,hs⟩,le_branchBound _ _,?_⟩
      have := Nat.mul_le_mul_left k h
      rw [Nat.succ_mul]
      omega
    refine ⟨F,p,U,V,⟨hf.standard,hf.aligned,hf.bound,hf.bounded,hf.positive,?_,
      hf.active.trans h₅,hf.wide⟩,hle,?_⟩
    · have := hf.price
      omega
    rw [Nat.succ_mul]
    omega

end QGCT.Quantum.Residual.Frame
