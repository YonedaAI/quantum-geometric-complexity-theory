module

public import QGCT.Quantum.ResidualFirst

/-!
# Changing local equations of binary gates
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A T : Finset (Fin n)}
    (D : Frame C A (fun _ => True)) {i j : Fin n} {x y : BitString n} {g : Fin C.size}

open scoped Classical

variable {E : Finset (Fin n)} {π : BitString n → Prop}
    {H : Finset (Fin C.size)}

/-- Change a set of binary descriptions while leaving the underlying
trace and the inactive certificates intact. Each new description is
proved on its own context, possibly under a stronger promise. -/
structure Revision (E : Finset (Fin n)) (π : BitString n → Prop) (H : Finset (Fin C.size)) where
  sub : H ⊆ D.binary
  form : Fin C.size → Form (Wire n C.size)
  pins : Fin C.size → Finset (Fin n)
  free : ∀ g ∈ H, Disjoint (pins g) (D.active ∩ E)
  prior : ∀ g ∈ H, ∀ p, Wire.gate p ∈ (form g).deps → p ∈ D.live ∧ p < g
  valid : ∀ g ∈ H, ∀ x, π x → Fixed x D.z (pins g) →
    (form g).eval (traceAt C x) = traceAt C x (.gate g)

namespace Revision

variable {D} (V : D.Revision E π H)

def apply : Frame C E π where
  active := D.active ∩ E
  sub := inter_subset_right
  live := D.live
  out := D.out
  output := D.output
  keep := D.keep
  z := D.z
  context g := if g ∈ H then V.pins g else D.context g
  free g := by
    split
    · exact V.free g (by assumption)
    exact (D.free g).mono_right inter_subset_left
  form g := if g ∈ H then V.form g else D.form g
  prior g p := by
    split
    · exact V.prior g (by assumption) p
    exact D.prior g p
  hard g := by
    split
    · exact fun _ => D.binary_subset (V.sub (by assumption))
    exact D.hard g
  explain g hg x px := by
    by_cases hh : g ∈ H
    · rw [ite_eq_left hh,ite_eq_left hh]
      exact V.valid _ hh x px
    rw [ite_eq_right hh,ite_eq_right hh]
    exact D.explain _ hg _ trivial
  cause g := if g ∈ H then (V.form g).deps else D.cause g
  earlier g p := by
    split
    · exact V.prior g (by assumption) p
    exact D.earlier g p
  covers g := by
    split
    · exact le_rfl
    exact D.covers g
  inactive g hg x y _ _ hv := by
    have hh : g ∉ H := fun h => hg (D.binary_subset (V.sub h))
    rw [ite_eq_right hh,ite_eq_right hh]
    exact D.inactive _ hg _ _ trivial trivial (fun _ hi =>
      hv _ (fun e => hi (mem_inter.mp e).1))

lemma bounded (hk : D.bounded K) (h : 2 ≤ K) : V.apply.bounded K := by
  intro g
  change (if g ∈ H then (V.form g).deps else D.cause g).card ≤ K
  split
  · exact (V.form g).card_deps.trans h
  exact hk g

lemma bound (hp : D.Bound P) (h : ∀ g ∈ H, (V.pins g).card ≤ P) : V.apply.Bound P := by
  intro g
  change (if g ∈ H then V.pins g else D.context g).card ≤ P
  split
  · exact h _ (by assumption)
  exact hp g

lemma binary : V.apply.binary ⊆ D.binary := by
  intro g hg
  by_cases h : g ∈ H
  · exact V.sub h
  have hb := V.apply.mem_binary.mp hg
  change (if g ∈ H then V.form g else D.form g).binary = true at hb
  rw [ite_eq_right h] at hb
  exact D.mem_binary.mpr hb

lemma payment (h : ∀ g ∈ H, (V.form g).binary = false) :
    V.apply.binary.card + H.card ≤ D.binary.card := by
  have hd : Disjoint V.apply.binary H := by
    apply disjoint_left.mpr
    intro g hg ht
    have hb := V.apply.mem_binary.mp hg
    change (if g ∈ H then V.form g else D.form g).binary = true at hb
    rw [ite_eq_left ht,h _ ht] at hb
    cases hb
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset V.binary V.sub)

end Revision

end Frame

end QGCT.Quantum.Residual
