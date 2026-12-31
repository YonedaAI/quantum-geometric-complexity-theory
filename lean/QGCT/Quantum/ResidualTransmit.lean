module

public import QGCT.Quantum.ResidualRich
public import QGCT.Quantum.ResidualFirst

/-!
# A signed transmission for each early unique reader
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

private lemma bit (b c u v a d : Bool) (hn : u ≠ v) (hm : a ≠ d)
    (h : u = b → a = c) (g : v = b → d = c) : a = sign (decide (b = c)) u := by
  cases b <;> cases c <;> cases u <;> cases v <;> cases a <;> cases d <;> simp_all [sign]

lemma phase (hi : i ∈ D.solo k) :
    ∃ s, ∀ x y, Varies x y {i} → Fixed x D.z (D.locks i) →
      sig C D.out x ≠ sig C D.out y → sig C (D.marker i) x = sign s (x i) := by
  obtain ⟨b,c,h⟩ := Form.force (D.mem_binary.mp (D.solo_spec hi).1)
    (mem_filter.mp (D.solo_read hi)).2
  have force (u : BitString (m*m)) (hu : Fixed u D.z (D.context (D.marker i)))
      (he : u i = b) : sig C (D.marker i) u = c := by
    let f := fun p => Atom.fixed (W:=Wire (m*m) C.size) (traceAt C u p)
    have hf : f (.input i) = .fixed b := congrArg Atom.fixed he
    have hval := (D.form (D.marker i)).eval_subst f (traceAt C u)
    rw [h f hf] at hval
    exact (D.explain _ (D.binary_subset (D.solo_spec hi).1) _ trivial hu).symm.trans hval.symm
  refine ⟨decide (b=c),?_⟩
  intro x y hv hx he
  obtain ⟨h₁,h₂,h₃⟩ := D.singleton_change hi hv hx he
  have hn : x i ≠ y i := by
    intro h
    exact he (congrArg _ (show x = y from funext fun j => by
      by_cases e : j = i
      · exact e.symm ▸ h
      exact hv _ (by simpa)))
  exact bit _ _ _ _ _ _ hn h₃ (force _ h₁) (force _ h₂)

def charges (B : Finset (Fin m)) (i : Fin (m*m)) :=
  D.locks i ∪ flags i ∪ internal B

lemma fee (hb : D.Bound P) (hi : i ∈ D.solo k) (hB : B.card ≤ t) :
    (D.charges B i).card ≤ k*P+2+t*t := by
  have h : (internal B).card ≤ t*t :=
    card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul hB hB)
  exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (D.lock_cost hb (D.solo_cap hi)) (flags_size _))) h)

lemma fee_free (B : Finset (Fin m)) (i : Fin (m*m)) :
    Disjoint (D.charges B i) (D.active ∩ eligible B) := by
  apply disjoint_union_left.mpr
  refine ⟨disjoint_union_left.mpr ⟨(D.locked_free i).mono_right inter_subset_left,?_⟩,?_⟩
  · exact disjoint_left.mpr fun _ h he => mem_compl.mp (flags_sub _ h)
      (eligible_sub _ (mem_inter.mp he).2)
  apply disjoint_left.mpr
  intro r hr he
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective r
  exact mem_compl.mp (internal_iff.mp (mem_inter.mp (mem_inter.mp he).2).2).1
    (internal_iff.mp hr).1

theorem transmit (hi : i ∈ D.solo k) (he : i ∈ eligible B)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hl : L ⊆ D.solo k) (ht : ∀ j ∈ L, D.marker i < D.marker j) :
    ∃ s, ∀ x, Enabled B L D.locks D.z x → Fixed x D.z (D.charges B i) →
      sig C (D.marker i) x = sign s (x i) := by
  obtain ⟨s,hs⟩ := D.phase hi
  refine ⟨s,?_⟩
  intro x hπ hx
  obtain ⟨T,hT,hk,hp⟩ := hπ (fun _ h => hx _ (mem_union_right _ h))
  obtain ⟨y,v,hxy,hyv,hf⟩ := hp _ he (fun _ h =>
    hx _ (mem_union_left _ (mem_union_right _ h)))
  have ha := (hT.trans hl).trans (D.solo_sub k)
  have hy : Fixed y D.z (D.locks i) := by
    intro r hr
    have hn : r ∉ T := fun e => disjoint_left.mp (D.locked_free i) hr (ha e)
    exact (hxy _ hn).symm.trans (hx _ (mem_union_left _ (mem_union_left _ hr)))
  have hu := D.delayed (hT.trans hl) hxy hk (D.binary_subset (D.solo_spec hi).1)
    (fun _ h => ht _ (hT h))
  rw [hu,hs _ _ hyv hy (D.out_change hc hf),hxy i (fun h => (ht _ (hT h)).false)]

end Frame

end QGCT.Quantum.Residual
