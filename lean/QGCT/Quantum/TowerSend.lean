module

public import QGCT.Quantum.TowerRelease

/-!
# Transmission and local costs on each new promise
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope QGCT.Quantum.Residual.Tower

namespace QGCT.Quantum.Residual.Frame

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon

variable {m k t l P : ℕ} {C : Circuit signature (m*m) 1}
    {i j : Fin (m*m)} {L S X : Finset (Fin (m*m))} {g h : Fin C.size}
    {H F : Finset (Fin m)} {x y : BitString (m*m)}
    {π : BitString (m*m) → Prop} {f : Fin (m*m) → Fin C.size}

open scoped Classical

def allowed (F : Finset (Fin m)) := (loops F)ᶜ

variable {D : Frame C (allowed F) π}

def chargesFor (D : Frame C (allowed F) π) (H : Finset (Fin m)) (R : Marks F l) (i : Fin (m*m)) :=
  D.pathLocks i ∪ R.flags i ∪ (internal H \ loops F)

def allowanceFor (k P t : ℕ) := P+pathBudget k P+2+t*t

lemma charge_bound (a : D.Port k i g) (R : Marks F l)
    (hp : D.Bound P) (hh : H.card ≤ t) :
    (D.chargesFor H R i).card ≤ allowanceFor k P t := by
  have h₁ := (card_union_le _ _).trans (Nat.add_le_add (a.fee hp) (R.amount i))
  have h₂ : (internal H \ loops F).card ≤ t*t :=
    (card_le_card sdiff_subset).trans
      (card_image_le.trans (by rw [card_product];exact Nat.mul_le_mul hh hh))
  exact (card_union_le _ _).trans ((Nat.add_le_add h₁ h₂).trans (by unfold allowanceFor;omega))

lemma reserve_expand (R : Marks F l) : allowed F ⊆ allowed (F \ R.pool) :=
  compl_le_compl (image_mono _ sdiff_subset)

lemma charge_sub (ha : D.aligned) (R : Marks F l) (H : Finset (Fin m)) (i : Fin (m*m)) :
    D.chargesFor H R i ⊆ allowed (F \ R.pool) := by
  apply union_subset
  · refine union_subset ((path_allowed ha _).trans (reserve_expand R)) ?_
    intro j hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hj
    exact mem_compl.mpr (by simp [off_loop,R.mem])
  exact Subset.trans (fun _ h => mem_compl.mpr (mem_sdiff.mp h).2) (reserve_expand R)

lemma charge_clear (R : Marks F l) (H : Finset (Fin m)) (i : Fin (m*m)) :
    Disjoint (D.chargesFor H R i) (D.active ∩ eligible H) := by
  refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨(D.path_free _).mono_right inter_subset_left,?_⟩,?_⟩
  · exact loop_free.mono (R.owned i) (inter_subset_right.trans (eligible_sub _))
  apply disjoint_left.mpr
  intro j hj hh
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
  exact (mem_compl.mp (internal_iff.mp (mem_inter.mp (mem_inter.mp hh).2).2).1)
    (internal_iff.mp (mem_sdiff.mp hj).1).1

theorem Port.send (a : D.Port k i g) (R : Marks F l)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hi : i ∈ eligible H) (hn : i ∉ L) (hl : D.Routes k f L)
    (ht : ∀ j ∈ L, g < f j)
    (hx : Added π H R L D.pathLocks D.z x)
    (hy : Fixed x D.z (D.chargesFor H R i)) :
    sig C g x = traceAt C x a.wire := by
  obtain ⟨U,hu,hz,hm⟩ := hx.2 (fun _ h => hy _ (mem_union_right _ h))
  obtain ⟨y,v,py,pv,hxy,hyv,hf⟩ := hm _ hi (fun _ h =>
    hy _ (mem_union_left _ (mem_union_right _ h)))
  have hh : D.Routes k f U := fun _ h => hl _ (hu h)
  have h₁ : Fixed x D.z (D.pathLocks i) := fun _ h =>
    hy _ (mem_union_left _ (mem_union_left _ h))
  have h₂ : Fixed y D.z (D.pathLocks i) := fun u h =>
    (hxy _ (fun e => disjoint_left.mp (D.path_free _) h (hh.sub e))).symm.trans (h₁ _ h)
  exact (hh.still hx.1 py hxy hz a (fun _ h => ht _ (hu h))).trans
    ((a.reveal py pv h₂ hyv (D.out_change hc hf)).trans
      ((a.source hx.1 py h₁ h₂).mpr (hxy _ (fun e => hn (hu e)))).symm)

end QGCT.Quantum.Residual.Frame
