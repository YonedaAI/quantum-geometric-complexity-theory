module

public import QGCT.Quantum.SpirePulses

/-!
# Releasing a blocked merge under the stronger promise
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

open QGCT.Quantum.Residual.Tower
open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon

variable {m k t l P : ℕ} {C : Circuit signature (m*m) 1}
    {i j : Fin (m*m)} {L S X T : Finset (Fin (m*m))} {g h : Fin C.size}
    {H F : Finset (Fin m)} {x y : BitString (m*m)}
    {π : BitString (m*m) → Prop} {f : Fin (m*m) → Fin C.size}

open scoped Classical

variable {D : Frame C (allowed F) π}

def Return.returnCharges (a : D.Return k i g) (H : Finset (Fin m)) (R : Marks F l) :=
  a.pins ∪ R.flags i ∪ (internal H \ loops F)

def returnBound (k P t : ℕ) := P + 3*(k*P)+5*P+2+t*t

lemma Return.charge_bound (a : D.Return k i g) (R : Marks F l)
    (hp : D.Bound P) (hh : H.card ≤ t) :
    (a.returnCharges H R).card ≤ returnBound k P t := by
  have h₁ := (card_union_le _ _).trans (Nat.add_le_add (a.cost hp) (R.amount i))
  have h₂ : (internal H \ loops F).card ≤ t*t :=
    (card_le_card sdiff_subset).trans
      (card_image_le.trans (by rw [card_product];exact Nat.mul_le_mul hh hh))
  exact (card_union_le _ _).trans ((Nat.add_le_add h₁ h₂).trans (by unfold returnBound;omega))

lemma Return.charge_sub (a : D.Return k i g) (ha : D.aligned) (R : Marks F l) (H : Finset (Fin m))  :
    a.returnCharges H R ⊆ allowed (F \ R.pool) := by
  apply union_subset
  · refine union_subset ((a.within ha).trans (reserve_expand R)) ?_
    intro j hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hj
    exact mem_compl.mpr (by simp [off_loop,R.mem])
  exact Subset.trans (fun _ h => mem_compl.mpr (mem_sdiff.mp h).2) (reserve_expand R)

lemma Return.charge_clear (a : D.Return k i g) (R : Marks F l) (H : Finset (Fin m))  :
    Disjoint (a.returnCharges H R) (D.active ∩ eligible H) := by
  refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨a.free.mono_right inter_subset_left,?_⟩,?_⟩
  · exact loop_free.mono (R.owned i) (inter_subset_right.trans (eligible_sub _))
  apply disjoint_left.mpr
  intro j hj hh
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
  exact (mem_compl.mp (internal_iff.mp (mem_inter.mp (mem_inter.mp hh).2).2).1)
    (internal_iff.mp (mem_sdiff.mp hj).1).1

theorem Return.send (a : D.Return k i g) (R : Marks F l)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hi : i ∈ eligible H) (hl : D.Pulses k f L)
    (ht : ∀ j ∈ L, g < f j)
    (hx : Added π H R L D.rails D.z x)
    (hy : Fixed x D.z (a.returnCharges H R)) :
    sig C g x = sig C a.partner x := by
  obtain ⟨U,hu,hz,hm⟩ := hx.2 (fun _ h => hy _ (mem_union_right _ h))
  obtain ⟨y,v,py,pv,hxy,hyv,hf⟩ := hm _ hi (fun _ h =>
    hy _ (mem_union_left _ (mem_union_right _ h)))
  have hh : D.Pulses k f U := fun _ h => hl _ (hu h)
  have h₁ : Fixed x D.z a.pins := fun _ h =>
    hy _ (mem_union_left _ (mem_union_left _ h))
  have h₂ : Fixed y D.z a.pins := fun u h =>
    (hxy _ (fun e => disjoint_left.mp a.free h (hh.sub e))).symm.trans (h₁ _ h)
  have he := hh.still hx.1 py hxy hz a (fun _ h => ht _ (hu h))
  have hn : sig C a.block x ≠ a.bit :=
    fun h => a.reveal py pv h₂ hyv (D.out_change hc hf) (he.symm.trans h)
  have hv : sig C a.block x = !a.bit := by
    cases e : sig C a.block x <;> cases q : a.bit <;> simp_all
  rw [a.core.equation hx.1 (fun _ h =>
    h₁ _ (mem_union_right _ (mem_union_left _ (mem_union_left _ h)))),
    show traceAt C x (.gate a.block) = !a.bit from hv,merge_passes]

end QGCT.Quantum.Residual.Frame
