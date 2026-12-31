module

public import QGCT.Cycles.Cut
public import QGCT.Cycles.TrackRank

/-!
# The mandatory correction cost and the extra unit from a failed route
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

open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber (LabelSupport)

variable [Fintype X] [DecidableEq X] {K : Type*} [Field K]
  {w : View D → ℕ} {r : ℕ}

def climbs (D : Network α X) (S : Set α) (π : Equiv.Perm X) (w : View D → ℕ) :=
  univ.filter fun x => w ((labels D π).source S x) < w ((labels D π).target S x)

theorem climb_bound (h : r ∈ ranks K (labels D π) S) (w : View D → ℕ) :
    #(climbs D S π w)≤r := by
  obtain ⟨U,hu,rfl⟩ := h
  have hv : LabelSupport (w ∘ (labels D π).source S) (w ∘ (labels D π).target S) U.val :=
    fun y x hn => congrArg w (hu y x hn)
  have ht := hv.order_bound (Equiv.refl _)
  have he : basisMap K (Equiv.refl (Row D))=1 := by ext;simp [Matrix.one_apply]
  rw [he] at ht
  exact ht

def internal (D : Network α X) : Finset (Row D) :=
  univ.image fun x : Fin D.length × X => (x.1.castSucc,x.2)

theorem internal_card (D : Network α X) :
    #(internal D) = D.length*Fintype.card X := by
  have hh : Function.Injective (fun x : Fin D.length × X => (x.1.castSucc,x.2)) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    simpa using he
  rw [internal,card_image_of_injective _ hh,card_univ,Fintype.card_prod,Fintype.card_fin]

theorem Rising.subset (h : Rising D S π w) : internal D ⊆ climbs D S π w := by
  intro x hx
  obtain ⟨⟨i,y⟩,_,rfl⟩ := mem_image.mp hx
  exact mem_filter.mpr ⟨mem_univ _,h i y⟩

theorem compulsory (h : r ∈ ranks K (labels D π) S) : D.length*Fintype.card X ≤ r := by
  rw [← internal_card]
  exact (card_le_card (plain_rising D S π).subset).trans (climb_bound h _)

theorem extra (h : r ∈ ranks K (labels D π) S) (s z : X) (hπ : π z=s)
    (ht : z∉reach S D {s}) : D.length*Fintype.card X+1 ≤ r := by
  have hn : (Fin.last D.length,z) ∉ internal D := by
    intro he
    obtain ⟨⟨i,y⟩,_,hi⟩ := mem_image.mp he
    have hh : i.castSucc=Fin.last D.length := congrArg Prod.fst hi
    exact Fin.castSucc_ne_last i hh
  have he : insert (Fin.last D.length,z) (internal D) ⊆ climbs D S π (height D S s) :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,boundary_rise D S s z π hπ ht⟩)
      (cut_rising D S s π).subset
  rw [← internal_card,← card_insert_of_notMem hn]
  exact (card_le_card he).trans (climb_bound h _)


end Switching

end QGCT.Cycles
