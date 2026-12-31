module

public import QGCT.Quantum.ContourSimple

/-!
# Paying for an entire basin on one common context
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k P e : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y H U V B F : Finset (Fin C.size)} {S T R E N : Finset (Fin n)}

open scoped Classical


variable {α : BitString n → Prop}

lemma LabTest.present (D : Frame C A π) (i : Fin n) (E S : Finset (Fin n))
    (U H : Finset (Fin C.size)) (z : BitString n) :
    D.Present (D.LabTest i E S (D.screenPins E U H) z) H :=
  fun _ h => ⟨h.1.1,fun _ hg => screenPins_gate h.2.1 hg⟩

lemma Regular.earliest (a : D.Regular k P X Y) (hi : i ∈ D.doubles k X Y) :
    D.marker i ∈ D.readers (.input i) := by
  have h := a.receives (mem_sdiff.mp hi).1
  unfold marker
  rw [dite_eq_left h]
  exact min'_mem _ _

lemma NoTrial.credit (h : D.NoTrial k K e X Y) (a : D.Regular k P X Y)
    (hb : D.Bound K) (hs : S ⊆ E) (he : E ⊆ D.doubles k X Y)
    (hi : i ∈ E) (z : BitString n) (hm : D.marker i ∈ B)
    (hg : ∀ g ∈ B, D.Clear Y g) (hu : ∀ g ∈ U, D.expense (.gate g) ≤ k)
    (he' : E.card + B.card ≤ e) (hu' : E.card + U.card ≤ e) (hh : H.card ≤ e)
    (hp : ∀ g ∈ B, D.SavesAt (D.LabTest i E S (D.screenPins E U H) z) g) :
    B.card < 4*S.card := by
  by_contra! hn
  have ht (j) (hj : j ∈ E) := (mem_sdiff.mp (he hj)).1
  have cost := screenPins_card (H:=H) hb (fun j hj => affordable (ht j hj)) hu
  let b : D.Trial k K e := {
    pivot := i
    labels := E
    retire := S
    value := z
    old := D.screenPins E U H
    gains := B
    focus := hi
    active := fun _ hj => active_selected (ht _ hj)
    chosen := hs
    cheap := affordable (ht _ hi)
    anchor := hm
    paid := fun _ hj => (hg _ hj).mass
    rate := hn
    cost := he'
    free := fun _ hj => mem_sdiff.mpr ⟨screenPins_allowed a.aligned hj,
      disjoint_left.mp (D.screenPins_free _ _ _) hj⟩
    fee := cost.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hu')
      (Nat.mul_le_mul_right _ hh))
    valid := hp }
  exact h b (disjoint_left.mpr fun _ he => selected_avoids (ht _ he))
    (disjoint_left.mpr fun _ h => (hg _ h).free)

lemma Regular.raw_count (a : D.Regular k P X Y) (hs : S ⊆ D.doubles k X Y) :
    (D.marks S).card = 2*S.card := by
  have h (i) (hi : i ∈ S) : (D.readers (.input i)).card ≤ 2 := by
    obtain ⟨g,hg⟩ := a.receives (mem_sdiff.mp (hs hi)).1
    obtain ⟨h,ht⟩ := twins_of_double (hs hi) hg
    rw [a.twins (mem_sdiff.mp (hs hi)).1 ht]
    exact card_le_two
  apply le_antisymm _ (independent.count a.independent hs)
  exact (Scope.Masking.Anchors.union_cost h).trans_eq (Nat.mul_comm _ _)

lemma Readers.assign (r : D.Readers k X Y) (hi : Set.InjOn r.tag (↑B : Set (Fin C.size))) :
    ∃ z : BitString n, ∀ g ∈ B, z (r.tag g) = r.bit g := by
  let _ : Nonempty (Fin C.size) := ⟨D.out⟩
  choose! f hf he using fun i h => mem_image.mp (show i ∈ B.image r.tag from h)
  exact ⟨fun i => r.bit (f i),fun g hg => congrArg _ (hi (hf _ (mem_image_of_mem _ hg))
    hg (he _ (mem_image_of_mem _ hg)))⟩

lemma Readers.forced (r : D.Readers k X Y) (hp : D.Present α H)
    (hs : ∀ x, α x → Fixed x z S) (hg : g ∈ D.frontline k X Y)
    (hh : g ∈ H) (he : r.tag g ∈ S) (hv : z (r.tag g) = r.bit g) :
    Settled C α (.gate g) :=
  (r.reads _ hg).forced_at hp hh (fun x hx => (hs x hx _ he).trans hv)

end QGCT.Quantum.Residual.Frame
