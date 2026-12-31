module

public import QGCT.Cycles.Tracks

/-!
# A temporal cut as a strict ordering on the visible labels
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}
variable {D : Network α X} {π : Equiv.Perm X}

abbrev View (D : Network α X) := (Fin (D.length+1) × X) × (α → Bool)

/-- Delay the entire reachable part of the network by more than one path length. -/
def height (D : Network α X) (S : Set α) (s : X) (z : View D) : ℕ :=
  z.1.1.val + if ∃ x ∈ reached S D s z.1.1.val,
    (layer D z.1.1.val).tag S x=(z.1.2,z.2) then D.length+1 else 0

theorem read_height (D : Network α X) (S : Set α) (s : X) (π : Equiv.Perm X)
    (i : Fin (D.length+1)) (x : X) :
    height D S s ((labels D π).source S (i,x)) =
      i.val + if x∈reached S D s i.val then D.length+1 else 0 := by
  have he : (∃ y ∈ reached S D s i.val, (layer D i.val).tag S y=(layer D i.val).tag S x) ↔
      x∈reached S D s i.val := by
    constructor
    · rintro ⟨y,hy,hh⟩
      exact (reached_closed s (Nat.le_of_lt_succ i.isLt) hh).mp hy
    exact fun hx => ⟨x,hx,rfl⟩
  rw [source_tag,height]
  simp only [Prod.mk.eta,he]

def Rising (D : Network α X) (S : Set α) (π : Equiv.Perm X) (w : View D → ℕ) :=
  ∀ (i : Fin D.length) (x : X), w ((labels D π).source S (i.castSucc,x)) <
    w ((labels D π).target S (i.castSucc,x))

theorem plain_rising (D : Network α X) (S : Set α) (π : Equiv.Perm X) :
    Rising D S π (fun z => z.1.1.val) := by
  intro i x
  rw [target_eq]
  change i.val < (cylinder D π (⟨i.val,by omega⟩,x)).1.val
  rw [cylinder_step D π i.val i.isLt]
  exact Nat.lt_succ_self _

theorem cut_rising (D : Network α X) (S : Set α) (s : X) (π : Equiv.Perm X) :
    Rising D S π (height D S s) := by
  intro i x
  have hroll : cylinder D π (i.castSucc,x) = (⟨i.val+1,by omega⟩,x) :=
    cylinder_step D π i.val i.isLt x
  rw [target_eq,hroll,read_height,read_height]
  have he : reached S D s i.val ⊆ reached S D s (i.val+1) := by
    rw [reached_next S D s i.isLt]
    exact Stage.stationary _ _ _
  simp only [Fin.val_castSucc]
  split_ifs with h h'
  · omega
  · exact False.elim (h' (he h))
  all_goals omega

theorem boundary_rise (D : Network α X) (S : Set α) (s z : X) (π : Equiv.Perm X)
    (hπ : π z=s) (ht : z∉reach S D {s}) :
    height D S s ((labels D π).source S (Fin.last D.length,z)) <
      height D S s ((labels D π).target S (Fin.last D.length,z)) := by
  rw [target_eq,cylinder_last,read_height,read_height]
  simp [hπ,ht]


end Switching

end QGCT.Cycles
