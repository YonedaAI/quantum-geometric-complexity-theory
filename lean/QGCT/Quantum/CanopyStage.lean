module

public import QGCT.Quantum.CanopyMaximal

/-!
# Choosing an economical residual frame
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {ρ n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}


variable {U V L M : Finset (Fin C.size)} {X' : Finset (Fin n)}
    {r s t l : Fin C.size}

theorem Batch.advance_exact (h : D.Batch P X Y Z H z) (ho : D.standard) (ha : D.aligned)
    (hk : D.bounded K) (hp : D.Bound P) (ht : 2 ≤ K) :
    ∃ F, D.Advances F K P ∧ F.active = D.active \ X ∧ F.mass.card+H.card ≤ D.mass.card := by
  let _ : Nonempty (Form (Wire n C.size)) := ⟨.pass (.fixed false)⟩
  choose! R Q f hu using h.edits
  let a : D.Change P X Y Z H z R Q f := ⟨h,hu⟩
  let F := a.apply.discard a.unused
  have h₁ : F.mass.card+H.card ≤ D.mass.card := by
    rw [← card_sdiff_add_card_eq_card (h.paid.trans h.charged)]
    exact Nat.add_le_add_right (card_le_card ((mass_discard a.unused).trans a.budget)) _
  have h₂ : F.active.card+X.card = D.active.card := card_sdiff_add_card_eq_card h.active
  refine ⟨F,⟨standard_discard a.unused (a.standard ho),aligned_discard a.unused (a.aligned ha),
    a.apply.discard_bounded a.unused (a.bounded hk ht),
    a.apply.discard_bound a.unused (a.bounded hk ht) (a.bound hp),
    sdiff_subset,sdiff_subset,?_⟩,rfl,h₁⟩
  have := h.gain
  omega

/-- Re-use an ordinary step after the chosen labels have been retired.
Only its price must be recomputed relative to the active set beforehand. -/
lemma canopy_step (ho : D.standard) (ha : D.aligned) (hk : D.bounded P)
    (hp : D.Bound P) (ht : 2 ≤ P) (hρ : 2 ≤ ρ) :
    ∃ X Y, D.closed P ρ X Y ∧ ∃ F z, ∃ S : Finset (Fin n),
      (D.retire S z).Advances F P (2*P+1) ∧
      ρ*F.mass.card+(3*ρ+1)*D.active.card ≤ ρ*D.mass.card+(3*ρ+1)*F.active.card ∧
      D.pressure X Y + 7*F.potential ≤ 7*D.potential + 1 := by
  obtain ⟨X,Y,Z,H,z,h,hs⟩ := D.maximal_census P hρ
  have hb : D.Bound (2*P+1) := fun g => (hp g).trans (by omega)
  obtain ⟨F,hF,hact,hf⟩ := h.batch.advance_exact ho ha hk hb ht
  obtain ⟨G,hG,hg⟩ := purge ho ha hk hb
  have ha' := card_le_card hG.active
  have hh := hG.price
  have h₁ := h.batch.work
  have h₂ := h.gain
  have hx : X.card ≤ H.card := by
    apply le_of_mul_le_mul_left _ (show 0 < ρ by omega)
    exact (Nat.mul_le_mul_right _ (by omega)).trans h₂
  have h₃ : F.live.card ≤ D.live.card := card_le_card hF.live
  have h₄ : F.mass.card+H.card ≤ D.mass.card := hf
  have h₅ := hF.price
  change 2*F.mass.card+7*(D.active \ X).card ≤ 2*D.mass.card+7*F.active.card at h₅
  have h₆ := card_sdiff_add_card_eq_card h.active
  have h₇ : (D.retire ∅ D.z).Advances G P (2*P+1) := by
    refine ⟨hG.standard,hG.aligned,hG.bounded,hG.bound,hG.live,?_,?_⟩
    · change G.active ⊆ D.active \ ∅
      simpa using hG.active
    change 2*G.mass.card+7*(D.active \ ∅).card ≤ 2*D.mass.card+7*G.active.card
    simpa using hh
  refine ⟨X,Y,hs,?_⟩
  unfold potential pressure
  by_cases h : F.mass.card+F.live.card ≤ G.mass.card+G.live.card
  · have h₈ := card_le_card hF.active
    change F.active.card ≤ (D.active \ X).card at h₈
    refine ⟨F,z,X,hF,?_,by omega⟩
    change F.active = (D.active \ X) \ ∅ at hact
    rw [sdiff_empty] at hact
    have h₉ := congrArg Finset.card hact
    rw [h₉,← h₆]
    linarith only [Nat.mul_le_mul_left ρ h₄,h₂]
  refine ⟨G,D.z,∅,h₇,?_,by omega⟩
  have hd := Nat.sub_add_cancel ha'
  linarith only [Nat.mul_le_mul_left ρ hh,Nat.mul_le_mul_right (D.active.card-G.active.card) hρ,
    hd,congrArg (ρ*·) hd]

def canopyNext (P : ℕ) := growth P (2*P+1) + P*2

def canopyBound : ℕ → ℕ → ℕ
  | 0, P => P
  | k+1, P => canopyBound k (canopyNext P)

lemma le_canopyBound (k P : ℕ) : P ≤ canopyBound k P := by
  induction k generalizing P with
  | zero => exact le_rfl
  | succ k ih =>
    rw [canopyBound]
    exact le_trans (by unfold canopyNext;omega) (ih _)

structure Halt (D F : Frame C A π) (p ρ : ℕ)
    (X : Finset (Fin n)) (Y : Finset (Fin C.size)) : Prop where
  standard : F.standard
  aligned : F.aligned
  bound : F.Bound p
  bounded : F.bounded p
  positive : 2 ≤ p
  price : ρ*F.mass.card+(3*ρ+1)*D.active.card ≤ ρ*D.mass.card+(3*ρ+1)*F.active.card
  active : F.active ⊆ D.active
  maximal : F.closed p ρ X Y

theorem canopyReach (ho : D.standard) (ha : D.aligned) (hk : D.bounded P)
    (hp : D.Bound P) (ht : 2 ≤ P) (k : ℕ) (hρ : 2 ≤ ρ) :
    ∃ F p X Y, D.Halt F p ρ X Y ∧ p ≤ canopyBound k P ∧
      k*F.pressure X Y ≤ 7*D.potential + k := by
  induction k generalizing D P with
  | zero =>
    obtain ⟨X,Y,Z,H,z,_,hs⟩ := D.maximal_census P hρ
    exact ⟨D,P,X,Y,⟨ho,ha,hp,hk,ht,le_rfl,le_rfl,hs⟩,le_rfl,by simp⟩
  | succ k ih =>
    obtain ⟨X,Y,hs,E,z,T,hE,hprice,he⟩ := canopy_step ho ha hk hp ht hρ
    have he₁ : E.Bound (canopyNext P) :=
      fun g => (hE.bound g).trans (Nat.le_add_right _ _)
    have he₂ : E.bounded (canopyNext P) :=
      fun g => (hE.bounded g).trans (Nat.le_add_left _ _)
    obtain ⟨F,p,U,V,hf,hle,hq⟩ := ih hE.standard hE.aligned he₂ he₁ (by unfold canopyNext;omega)
    by_cases h : D.pressure X Y ≤ F.pressure U V
    · refine ⟨D,P,X,Y,⟨ho,ha,hp,hk,ht,le_rfl,le_rfl,hs⟩,le_canopyBound _ _,?_⟩
      have := Nat.mul_le_mul_left k h
      rw [Nat.succ_mul]
      omega
    refine ⟨F,p,U,V,⟨hf.standard,hf.aligned,hf.bound,hf.bounded,hf.positive,?_,hf.active.trans (hE.active.trans sdiff_subset),hf.maximal⟩,hle,?_⟩
    · have := hprice
      have := hf.price
      omega
    rw [Nat.succ_mul]
    omega

theorem canopyStart (A : Finset (Fin n)) (ho : C.outputs 0 = .gate g) (k : ℕ) (hρ : 2 ≤ ρ) :
    ∃ F p X Y, (start A g ho).Halt F p ρ X Y ∧ p ≤ canopyBound k 2 ∧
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
  obtain ⟨F,p,X,Y,hs,hle,hu⟩ := canopyReach (start_standard ho) ha hk hp (by decide) k hρ
  change k*F.pressure X Y ≤ 7*D.potential+k at hu
  exact ⟨F,p,X,Y,hs,hle,by omega⟩

end Frame
end QGCT.Quantum.Residual
