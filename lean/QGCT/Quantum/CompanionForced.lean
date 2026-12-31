module

public import QGCT.Quantum.OutletRatio

/-!
# A neutral side input at every promised singleton transmission
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {D : Frame C A (fun _ => True)} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}


variable {U V L M : Finset (Fin C.size)} {X' : Finset (Fin n)}
    {r s t l : Fin C.size}
variable {J B : Finset (Fin C.size)}

def companions (D : Frame C A (fun _ => True)) (S : Finset (Fin n)) :=
  S.biUnion fun i => D.parents (D.marker i)

lemma companions_loss (D : Frame C A (fun _ => True)) (hs : S ⊆ T) :
    (D.companions T ∩ D.binary).card ≤ (D.companions S ∩ D.binary).card +
      2*(T.card-S.card) := by
  have hu : D.companions T ∩ D.binary ⊆ (D.companions S ∩ D.binary) ∪ D.companions (T \ S) := by
    intro g hg
    obtain ⟨h,hb⟩ := mem_inter.mp hg
    obtain ⟨i,hi,hr⟩ := mem_biUnion.mp h
    by_cases he : i ∈ S
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨_,he,hr⟩,hb⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨hi,he⟩,hr⟩)
  refine (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  rw [← card_sdiff_of_subset hs,mul_comm]
  exact Scope.Masking.Anchors.union_cost fun _ _ => D.parents_card _

end Frame

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon

namespace Frame

variable {m k t K P d : ℕ} {C : Circuit signature (m*m) 1}
    {D : Frame C (arcInputs m) (fun _ => True)}
    {i j : Fin (m*m)} {L S T : Finset (Fin (m*m))} {g h : Fin C.size}
    {B : Finset (Fin m)} {x y : BitString (m*m)}

open scoped Classical

variable {X : Finset (Fin (m*m))} {Y : Finset (Fin C.size)} {p : ℕ}

/-- A gate supplying the other argument of a unique binary reader is
itself forced on the transmission promise. The argument must stay in
the passing state even when the raw bit masks the reader. -/
lemma Rules.fixed_companion (a : D.Rules p X Y) (hi : i ∈ D.solo k) (he : i ∈ eligible B)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hl : L ⊆ D.solo k) (ht : ∀ j ∈ L, D.marker i < D.marker j)
    (hg : g ∈ D.parents (D.marker i)) :
    ∃ b, ∀ x, Enabled B L D.locks D.z x → Fixed x D.z (D.charges B i) →
      sig C g x = b := by
  have hd := D.solo_spec hi
  have hp : D.marker i ∈ D.exits g :=
    mem_filter.mpr ⟨D.binary_subset hd.1,(mem_filter.mp hg).2⟩
  obtain ⟨b,hb⟩ := a.two (D.binary_mass hd.1) (D.solo_read hi) hp (by simp)
  refine ⟨!b,?_⟩
  intro x hπ hx
  obtain ⟨T,hT,hk,ht'⟩ := hπ (fun _ h => hx _ (mem_union_right _ h))
  obtain ⟨y,v,hxy,hyv,hf⟩ := ht' _ he (fun _ h =>
    hx _ (mem_union_left _ (mem_union_right _ h)))
  have ha := (hT.trans hl).trans (D.solo_sub k)
  have hy : Fixed y D.z (D.locks i) := by
    intro r hr
    have hn : r ∉ T := fun e => disjoint_left.mp (D.locked_free i) hr (ha e)
    exact (hxy _ hn).symm.trans (hx _ (mem_union_left _ (mem_union_left _ hr)))
  have hg' := (D.prior _ _ (mem_filter.mp hg).2).1
  have h₁ := D.delayed (hT.trans hl) hxy hk hg'
    (fun _ h => (exit_lt hp).trans (ht _ (hT h)))
  have h₂ := D.delayed (singleton_subset_iff.mpr hi) hyv (by simpa using hy) hg'
    (fun _ h => by rw [mem_singleton.mp h];exact exit_lt hp)
  obtain ⟨u,w,hne⟩ := D.singleton_change hi hyv hy (D.out_change hc hf)
  have hn : sig C g y ≠ b := by
    intro h
    apply hne
    have force (x) (hu : Fixed x D.z (D.context (D.marker i))) (e : sig C g x = b) :
        sig C (D.marker i) x = b := by
      rw [sig,← D.explain _ (D.binary_subset hd.1) _ trivial hu]
      unfold sig at e
      rcases hb.swap with f|f
      · rw [f,merge_eval,e,merge_forces]
      rw [f,merge_eval,merge_comm,e,merge_forces]
    exact (force _ u h).trans (force _ w (h₂.symm.trans h)).symm
  exact h₁.trans (by cases b <;> cases he : sig C g y <;> simp_all)

end Frame
end QGCT.Quantum.Residual
