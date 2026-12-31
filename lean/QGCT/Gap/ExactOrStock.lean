module

public import QGCT.Gap.ExactOrRigidity

/-!
# Supplying active polarities from inversion tokens

An active wire is supplied in all the raw orientations
represented by its label. In the signed simulation a cold
wire needs just the raw orientation obtained at its gate.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.ExactOr

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open Certificate
open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z u v w : Wire n}
  {A : Book n} {G : Finset (Wire n)} {ρ σ : Slice n r}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {hg : g (ground r) = false}
  {R : BitString r → Prop} {a b : BitString r} {p q : Row} {i j l : Vertex}

variable {Q : Program signature r m} {Q' : Program signature r k}
  {W : Finset (Wire r)} {d c : ℕ} {F : Bool → Bool → Bool}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

def Supplies (ρ : Slice n r) (A : Book n) (b : BitString r)
    (Q : Program signature r m) (W : Finset (Wire r)) (x : Wire n) :=
  ∀ y ∈ A, A.tag y = x → Models ρ b Q W y

theorem Supplies.mono (h : Supplies ρ A b Q W x)
    (hq : available interpretation Q ⊆ available interpretation Q') {V : Finset (Wire r)}
    (hw : W ⊆ V) : Supplies ρ A b Q' V x := by
  intro y hy he
  obtain ⟨u,hu,hv⟩ := h _ hy he
  exact ⟨u,hu.mono hq,fun s hs => hv s (fun _ hz => hs _ (hw hz))⟩

structure Ready (ρ : Slice n r) (A : Book n) (b : BitString r)
    (Q : Program signature r m) (W : Finset (Wire r)) (x : Wire n) : Prop where
  one : ∃ u ∈ A, A.tag u = x ∧ Models ρ b Q W u
  full : ¬(A.mixed = true ∧ ρ.Cold x) → Supplies ρ A b Q W x

theorem Ready.mono (h : Ready ρ A b Q W x)
    (hq : available interpretation Q ⊆ available interpretation Q') : Ready ρ A b Q' W x := by
  obtain ⟨u,hu,he,y,hy,hv⟩ := h.one
  exact ⟨⟨_,hu,he,y,hy.mono hq,hv⟩,fun hh => (h.full hh).mono hq Finset.Subset.rfl⟩

theorem Ready.active (h : Ready ρ A b Q W x) (hn : ¬Good P A ρ x) :
    Supplies ρ A b Q W x := by
  apply h.full
  obtain ⟨u,hu,he,_⟩ := h.one
  exact fun ⟨ha,hc⟩ => hn (.low hc ⟨_,hu,he,Or.inr ha⟩)

theorem Ready.signal (h : Ready ρ A b Q W x) (hl : HasLow ρ A x) :
    ∃ u, A.tag u = x ∧ A.Allows (u (ref ρ)) ∧ Models ρ b Q W u := by
  by_cases ha : A.mixed = true
  · obtain ⟨u,_,he,hm⟩ := h.one
    exact ⟨u,he,Or.inr ha,hm⟩
  obtain ⟨u,hu,he,hv⟩ := hl
  exact ⟨u,he,hv,h.full (fun h => ha h.1) _ hu he⟩

theorem supply (h : Models ρ b Q W x) (hx : x ∈ A) :
    ∃ k, ∃ Q' : Program signature r k, available interpretation Q ⊆ available interpretation Q' ∧
      Ready ρ A b Q' W (A.tag x) ∧ k ≤ m + A.due ρ (A.tag x) ∧
      Q'.cost bcost = Q.cost bcost := by
  by_cases hh : ¬(A.mixed = true ∧ ρ.Cold (A.tag x)) →
      ∀ y ∈ A, A.tag y = A.tag x → y = x
  · exact ⟨_,Q,Set.Subset.rfl,⟨⟨_,hx,rfl,h⟩,
      fun hn _ hy he => (hh hn _ hy he).symm ▸ h⟩,Nat.le_add_right _ _,rfl⟩
  push Not at hh
  obtain ⟨hn,y,_,he,hy'⟩ := hh
  have hd : A.due ρ (A.tag x) = 1 := by
    rw [Book.due,ite_eq_right (fun h => hn h.1 h.2),Book.extra,ite_eq_left (Book.collision he.symm hy'.symm)]
  obtain ⟨u,hu,hw⟩ := h
  obtain ⟨Q',hq,hv,hc⟩ := hu.flip
  refine ⟨_,Q',hq,⟨⟨_,hx,rfl,u,hu.mono hq,hw⟩,?_⟩,by omega,hc⟩
  intro _ v _ he
  by_cases ha : x = v
  · subst v
    exact ⟨u,hu.mono hq,hw⟩
  have hp : normalize x = normalize v := by rw [← A.normalize_tag x,← A.normalize_tag v,he]
  rw [same_orientation hp ha]
  exact ⟨_,hv,fun s hs => congrArg Bool.not (hw s hs)⟩

end QGCT.Gap.PairTests.Isolation.ExactOr
