module

public import QGCT.Quantum.RidgeLift
public import QGCT.Quantum.RidgeFamily
public import QGCT.Quantum.TowerSend

/-!
# Forcing a common operand on the stronger promise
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

variable {e : ℕ} {μ : Fin (m*m) → Fin (m*m)}

def interlockBound (k e P t : ℕ) := P + (2+e)*(k*P) + 3*P + 4 + t*t

namespace Interlock

variable (a : D.Interlock k e i j g)

def charges (a : D.Interlock k e i j g) (H : Finset (Fin m)) (R : Marks F l) :=
  a.pins ∪ (R.flags i ∪ R.flags j) ∪ (internal H \ loops F)

include a

lemma charge_bound (R : Marks F l) (hp : D.Bound P) (hh : H.card ≤ t) :
    (a.charges H R).card ≤ interlockBound k e P t := by
  have h₁ := (card_union_le _ _).trans (Nat.add_le_add (a.fee hp)
    ((card_union_le _ _).trans (Nat.add_le_add (R.amount i) (R.amount j))))
  have h₂ : (internal H \ loops F).card ≤ t*t :=
    (card_le_card sdiff_subset).trans
      (card_image_le.trans (by rw [card_product];exact Nat.mul_le_mul hh hh))
  exact (card_union_le _ _).trans ((Nat.add_le_add h₁ h₂).trans (by unfold interlockBound;omega))

lemma charge_sub (ha : D.aligned) (R : Marks F l) (H : Finset (Fin m)) :
    a.charges H R ⊆ allowed (F \ R.pool) := by
  have he (i) : R.flags i ⊆ allowed (F \ R.pool) := by
    intro j hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hj
    exact mem_compl.mpr (by simp [off_loop,R.mem])
  exact union_subset (union_subset ((a.within ha).trans (reserve_expand R))
    (union_subset (he i) (he j)))
    (Subset.trans (fun _ h => mem_compl.mpr (mem_sdiff.mp h).2) (reserve_expand R))

lemma charge_clear (R : Marks F l) (H : Finset (Fin m)) :
    Disjoint (a.charges H R) (D.active ∩ eligible H) := by
  refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨a.free.mono_right inter_subset_left,?_⟩,?_⟩
  · exact loop_free.mono (union_subset (R.owned i) (R.owned j))
      (inter_subset_right.trans (eligible_sub _))
  apply disjoint_left.mpr
  intro j hj hh
  obtain ⟨⟨u,v⟩,rfl⟩ := finProdFinEquiv.surjective j
  exact (mem_compl.mp (internal_iff.mp (mem_inter.mp (mem_inter.mp hh).2).2).1)
    (internal_iff.mp (mem_sdiff.mp hj).1).1

theorem send (R : Marks F l)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hi : i ∈ eligible H) (hj : j ∈ eligible H) (hl : D.Interlocks k e μ f L)
    (ht : ∀ j ∈ L, g < f j)
    (hx : Projected π H R L D.locks D.z x)
    (hy : Fixed x D.z (a.charges H R)) :
    sig C g x = !a.control := by
  obtain ⟨U,hu,hz,hm⟩ := hx.2 (fun _ h => hy _ (mem_union_right _ h))
  have h₁ : Fixed x D.z a.pins := fun _ h =>
    hy _ (mem_union_left _ (mem_union_left _ h))
  have h₂ : Fixed x D.z (R.flags i ∪ R.flags j) := fun _ h =>
    hy _ (mem_union_left _ (mem_union_right _ h))
  obtain ⟨y,py,hxy,hh⟩ := hm _ hi (fun _ h => h₂ _ (mem_union_left _ h))
  have h₃ : ∀ t ∈ ({i,j} : Finset _), Fixed x D.z (R.flags t) := by
    intro t he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact fun _ h => h₂ _ (mem_union_left _ h)
    exact fun _ h => h₂ _ (mem_union_right _ h)
  have hl' := hl.mono hu
  have hv := hl'.still hx.1 py hxy hz (D.prior _ _ (feeds a.main.right)).1
    (fun _ h => ht _ (hu h))
  apply hv.trans
  apply a.reveal (screenPins_move h₁ hl'.sub hxy)
  intro u hv
  obtain ⟨pu,he⟩ := hh _ (insert_subset hi (singleton_subset_iff.mpr hj)) h₃ _ hv
  have h : traceAt C u (C.outputs 0) = directedHamiltonian m u := congrFun (hc u) 0
  rw [D.output] at h
  exact ⟨pu,h.trans he⟩

end Interlock

end QGCT.Quantum.Residual.Frame
