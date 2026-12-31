module

public import QGCT.Quantum.CompanionForced

/-!
# Charging distinct predecessors in the same promised revision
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
    {D : Frame C (arcInputs m) (fun _ => True)}
    {i j : Fin (m*m)} {L S T : Finset (Fin (m*m))} {g h : Fin C.size}
    {B : Finset (Fin m)} {x y : BitString (m*m)}

open scoped Classical

variable {X : Finset (Fin (m*m))} {Y : Finset (Fin C.size)} {p : ℕ}

lemma Rules.not_parent (a : D.Rules p X Y) (hi : i ∈ D.solo k) (he : i ∈ eligible B)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hl : L ⊆ D.solo k) (ht : ∀ j ∈ L, D.marker i < D.marker j)
    (hj : j ∈ D.solo k) (hj' : j ∈ eligible B)
    (hr : Robust (Enabled B L D.locks D.z) (directedHamiltonian m) (eligible B) d)
    (hs : (D.charges B i ∪ D.locks j).card ≤ d) :
    D.marker j ∉ D.parents (D.marker i) := by
  intro hg
  obtain ⟨b,hb⟩ := a.fixed_companion hi he hc hl ht hg
  have ha := D.solo_sub _ hj
  have hn : j ∉ D.charges B i ∪ D.locks j :=
    notMem_union.mpr ⟨fun h => disjoint_left.mp (D.fee_free _ _) h (mem_inter.mpr ⟨ha,hj'⟩),
      fun h => disjoint_left.mp (D.locked_free _) h ha⟩
  obtain ⟨x,y,hx,hy,hz,hv,hf⟩ := hr _ hj' _ hn hs D.z
  have hu : Varies x y {j} := fun _ h => hv _ (by simpa using h)
  have he' := D.singleton_change hj hu (fun _ h => hz _ (mem_union_right _ h)) (D.out_change hc hf)
  apply he'.2.2
  have h₁ : Fixed x D.z (D.charges B i) := fun _ h => hz _ (mem_union_left _ h)
  have h₂ : Fixed y D.z (D.charges B i) := fun r h =>
    (hv r (fun e => hn (mem_union_left _ (e ▸ h)))).symm.trans (h₁ _ h)
  exact (hb x hx h₁).trans (hb y hy h₂).symm

theorem Rules.issue_pair (a : D.Rules p X Y)
    (hm : 2 ≤ m) (hb : D.Bound P) (hK : D.bounded K) (het : 2 ≤ K)
    (hB : B.card ≤ t) (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hW : S ⊆ D.solo k) (he : S ⊆ eligible B)
    (hi : Set.InjOn D.marker ↑S) (hL : L ⊆ D.solo k)
    (hcut : ∀ i ∈ S, ∀ j ∈ L, D.marker i < D.marker j)
    (hr : Robust (Enabled B L D.locks D.z) (directedHamiltonian m) (eligible B) d)
    (hd : 2*(invoice k P t) ≤ d) :
    ∃ F : Frame C (eligible B) (Enabled B L D.locks D.z),
      F.Bound (invoice k P t) ∧ F.bounded K ∧
      D.active.card ≤ F.active.card+2*t*m ∧
      F.binary.card+S.card+(D.companions S ∩ D.binary).card ≤ D.binary.card := by
  let G := S.image D.marker
  let H := G ∪ (D.companions S ∩ D.binary)
  have hs : H ⊆ D.binary :=
    union_subset (image_subset_iff.mpr fun _ h => (D.solo_spec (hW h)).1) inter_subset_right
  have hdis : Disjoint G (D.companions S ∩ D.binary) := by
    apply disjoint_left.mpr
    intro g hg hh
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
    obtain ⟨i,hi,hg⟩ := mem_biUnion.mp (mem_inter.mp hh).1
    apply a.not_parent (hW hi) (he hi) hc hL (hcut _ hi) (hW hj) (he hj) hr _ hg
    have := D.fee hb (hW hi) hB
    have := D.lock_cost hb (D.solo_cap (hW hj))
    have := card_union_le (D.charges B i) (D.locks j)
    unfold invoice at hd
    omega
  have localEq (g) (hg : g ∈ H) :
      ∃ i : Fin (m*m), ∃ w : Atom (Wire (m*m) C.size), i ∈ S ∧
        (∀ q, Wire.gate q ∉ w.deps) ∧
        ∀ x, Enabled B L D.locks D.z x → Fixed x D.z (D.charges B i) →
          w.eval (traceAt C x) = sig C g x := by
    rcases mem_union.mp hg with e|e
    · obtain ⟨i,h,rfl⟩ := mem_image.mp e
      obtain ⟨s,hs⟩ := D.transmit (hW h) (he h) hc hL (hcut _ h)
      exact ⟨i,.lit (.input i) s,h,by simp [Atom.deps],fun _ hx hy => (hs _ hx hy).symm⟩
    obtain ⟨i,h,hg⟩ := mem_biUnion.mp (mem_inter.mp e).1
    obtain ⟨b,hb⟩ := a.fixed_companion (hW h) (he h) hc hL (hcut _ h) hg
    exact ⟨i,.fixed b,h,by simp [Atom.deps],fun _ hx hy => (hb _ hx hy).symm⟩
  let _ : Nonempty (Fin (m*m)) := ⟨⟨0,Nat.mul_pos (by omega) (by omega)⟩⟩
  let _ : Nonempty (Atom (Wire (m*m) C.size)) := ⟨.fixed false⟩
  choose! i w hS ht using localEq
  let V : D.Revision (eligible B) (Enabled B L D.locks D.z) H := {
    sub := hs
    form g := .pass (w g)
    pins g := D.charges B (i g)
    free g _ := D.fee_free _ _
    prior := fun _ hg q h => ((ht _ hg).1 q h).elim
    valid g hg x px hx := (ht g hg).2 x px hx
  }
  have hbound : D.Bound (invoice k P t) :=
    fun g => (hb g).trans (Nat.le_add_right _ _)
  refine ⟨V.apply,V.bound hbound ?_,V.bounded hK het,?_,?_⟩
  · exact fun g hg => (D.fee hb (hW (hS _ hg)) hB).trans (Nat.le_add_left _ _)
  · have hx := loss D.sub B
    exact hx.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 hB)) _)
  have hh := V.payment (fun _ _ => rfl)
  unfold H at hh
  rw [card_union_of_disjoint hdis,show G.card = S.card from card_image_of_injOn hi] at hh
  rwa [add_assoc]

end Frame
end QGCT.Quantum.Residual
