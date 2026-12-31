module

public import QGCT.Quantum.TowerReveal

/-!
# A simultaneous revision on a stronger promise
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope QGCT.Quantum.Residual.Tower

namespace QGCT.Quantum.Residual.Frame

variable {n P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {x y z : BitString n}
    {g h q : Fin C.size} {p : Wire n C.size}

open scoped Classical

variable {H : Finset (Fin C.size)}

variable {S : Finset (Fin n)}

variable {U : Finset (Fin C.size)}
variable {J : Finset (Fin C.size)}

variable {E U : Finset (Fin n)} {ψ : BitString n → Prop}

/-- A family of local replacements, using only a subset of the previous operands.
The newly active set is U and all old assignments remain compatible. -/
structure Release (D : Frame C A π) (E U : Finset (Fin n)) (ψ : BitString n → Prop)
    (H : Finset (Fin C.size)) (P : ℕ) where
  chosen : H ⊆ D.mass
  reserve : A ⊆ E
  keep : U ⊆ D.active
  smaller : ∀ x, ψ x → π x
  port : Fin C.size → Form (Wire n C.size)
  pins : Fin C.size → Finset (Fin n)
  operand : ∀ g ∈ H, Light (port g) ∧ (port g).deps ⊆ (D.form g).deps
  free : ∀ g ∈ H, Disjoint (pins g) U
  aligned : ∀ g ∈ H, pins g ⊆ E
  bound : ∀ g ∈ H, (pins g).card ≤ P
  valid : ∀ g ∈ H, ∀ x, ψ x → Fixed x D.z (pins g) → sig C g x = (port g).eval (traceAt C x)

namespace Release

variable (a : D.Release E U ψ H P)

def updated : Frame C E ψ where
  active := U
  sub := (a.keep.trans D.sub).trans a.reserve
  live := D.live
  out := D.out
  output := D.output
  keep := D.keep
  z := D.z
  context g := if g ∈ H then a.pins g else D.context g
  free g := by
    split
    · exact a.free _ (by assumption)
    exact (D.free _).mono_right a.keep
  form g := if g ∈ H then a.port g else D.form g
  prior g q := by
    split
    · rename_i hg
      exact fun hh => D.prior _ _ ((a.operand _ hg).2 hh)
    exact D.prior g q
  hard g := by
    split
    · rename_i hg
      exact fun h => (Bool.false_ne_true ((a.operand _ hg).1.thin.symm.trans h)).elim
    exact D.hard g
  explain g hg x px := by
    split
    · rename_i hh
      exact fun hx => (a.valid g hh x px hx).symm
    exact D.explain g hg x (a.smaller x px)
  cause := D.cause
  earlier := D.earlier
  covers g := by
    split
    · rename_i hg
      exact (a.operand _ hg).2.trans (D.covers g)
    exact D.covers g
  inactive g hg x y px py hv := by
    have he : g ∉ H := fun hh => hg (D.mass_live (a.chosen hh))
    rw [ite_eq_right he]
    exact D.inactive _ hg _ _ (a.smaller x px) (a.smaller y py)
      (fun _ hn => hv _ (fun h => hn (a.keep h)))

lemma standard (h : D.standard) : a.updated.standard := by
  intro g
  change Ordinary (if g ∈ H then _ else _)
  split
  · exact (a.operand _ (by assumption)).1.ordinary
  exact h g

lemma contexts (h : D.aligned) : a.updated.aligned := by
  intro g
  change (if g ∈ H then _ else _) ⊆ E
  split
  · exact a.aligned _ (by assumption)
  exact (h g).trans a.reserve

lemma cost (h : D.Bound P) : a.updated.Bound P := by
  intro g
  change (if g ∈ H then a.pins g else D.context g).card ≤ P
  split
  · exact a.bound _ (by assumption)
  exact h g

lemma gain : a.updated.mass.card + H.card ≤ D.mass.card := by
  have hs : a.updated.mass ⊆ D.mass \ H := by
    intro g hg
    obtain ⟨hl,hn⟩ := mem_filter.mp hg
    change ¬ Light (if g ∈ H then _ else _) at hn
    by_cases h : g ∈ H
    · rw [ite_eq_left h] at hn
      exact (hn (a.operand _ h).1).elim
    rw [ite_eq_right h] at hn
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hl,hn⟩,h⟩
  exact (Nat.add_le_add_right (card_le_card hs) _).trans_eq
    (card_sdiff_add_card_eq_card a.chosen)

end Release

end QGCT.Quantum.Residual.Frame
