module

public import QGCT.Quantum.ResidualTransmit
public import QGCT.Quantum.ResidualRevision

/-!
# Charging conditional transmissions before further eliminations
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon

namespace Frame

variable {m k t K P d : ℕ} {C : Circuit signature (m*m) 1}
    (D : Frame C (arcInputs m) (fun _ => True))
    {i j : Fin (m*m)} {L S T : Finset (Fin (m*m))} {g : Fin C.size}
    {B : Finset (Fin m)} {x y : BitString (m*m)}

open scoped Classical

def clean : Prop := ∀ g, D.context g ⊆ arcInputs m

lemma locks_sub (h : D.clean) (i : Fin (m*m)) : D.locks i ⊆ arcInputs m := by
  intro r hr
  obtain ⟨p,_,hp⟩ := mem_biUnion.mp hr
  exact h p.1 hp

lemma position (h : D.clean) (hi : i ∈ D.solo k) :
    D.locks i ⊆ arcInputs m ∧ i ∉ D.locks i :=
  ⟨D.locks_sub h i,fun he => disjoint_left.mp (D.locked_free i) he (D.solo_sub _ hi)⟩

lemma loss (h : S ⊆ arcInputs m) (B : Finset (Fin m)) :
    S.card ≤ (S ∩ eligible B).card + 2*B.card*m := by
  have he := eligible_size B
  have hu := card_union_add_card_inter S (eligible B)
  have hs := card_le_card (union_subset h (eligible_sub B))
  rw [card_arcInputs] at hs
  omega

def invoice (k P t : ℕ) := P + (k*P+2+t*t)

theorem issue (hm : 2 ≤ m) (hb : D.Bound P) (hK : D.bounded K) (het : 2 ≤ K)
    (hB : B.card ≤ t) (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hW : S ⊆ D.solo k) (he : S ⊆ eligible B)
    (hi : Set.InjOn D.marker ↑S) (hL : L ⊆ D.solo k)
    (hcut : ∀ i ∈ S, ∀ j ∈ L, D.marker i < D.marker j) :
    ∃ F : Frame C (eligible B) (Enabled B L D.locks D.z),
      F.Bound (invoice k P t) ∧ F.bounded K ∧
      D.active.card ≤ F.active.card+2*t*m ∧ F.binary.card+S.card ≤ D.binary.card := by
  let H := S.image D.marker
  have hs : H ⊆ D.binary := image_subset_iff.mpr fun _ h => (D.solo_spec (hW h)).1
  have localEq (g) (hg : g ∈ H) :
      ∃ i : Fin (m*m), ∃ s, i ∈ S ∧
        ∀ x, Enabled B L D.locks D.z x → Fixed x D.z (D.charges B i) →
          sig C g x = sign s (x i) := by
    obtain ⟨i,h,rfl⟩ := mem_image.mp hg
    obtain ⟨s,hs⟩ := D.transmit (hW h) (he h) hc hL (hcut _ h)
    exact ⟨i,s,h,hs⟩
  let _ : Nonempty (Fin (m*m)) := ⟨⟨0,Nat.mul_pos (by omega) (by omega)⟩⟩
  choose! i s hS ht using localEq
  let V : D.Revision (eligible B) (Enabled B L D.locks D.z) H := {
    sub := hs
    form g := .pass (.lit (.input (i g)) (s g))
    pins g := D.charges B (i g)
    free g _ := D.fee_free _ _
    prior := by simp [Form.deps,Atom.deps]
    valid g hg x px hx := (ht g hg x px hx).symm
  }
  have hbound : D.Bound (invoice k P t) :=
    fun g => (hb g).trans (Nat.le_add_right _ _)
  refine ⟨V.apply,V.bound hbound ?_,V.bounded hK het,?_,?_⟩
  · exact fun g hg => (D.fee hb (hW (hS _ hg)) hB).trans (Nat.le_add_left _ _)
  · have hx := loss D.sub B
    exact hx.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 hB)) _)
  have hh := V.payment (fun _ _ => rfl)
  rw [show H.card = S.card from card_image_of_injOn hi] at hh
  exact hh

end Frame

end QGCT.Quantum.Residual
