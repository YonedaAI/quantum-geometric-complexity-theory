module

public import QGCT.Gap.PairUnrestricted
public import QGCT.Gap.PairLower

/-!
# Six robust inputs in every block

Evaluate one block against any rejected background.
The two witness rows in the block then certify essential
dependence for the full disjunction.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {I : Type} {e : I × Vertex ≃ Fin n}

set_option maxRecDepth 4096 in
theorem seven_tests : ∀ i j : Vertex, j ≠ 6 → i ≠ j → ∀ b : Bool, ∃ k : Vertex,
    seven (testRow i j k b true) ≠ seven (testRow i j k b false) := by decide

theorem seven_stable (j : Vertex) (hj : j ≠ 6) : Stable seven j := by
  intro i hi b
  obtain ⟨k,hk⟩ := seven_tests i j hj hi b
  refine ⟨_,_,hk,?_,by simp [testRow,hi.symm],by simp [testRow,hi.symm]⟩
  intro u hu
  by_contra hn
  exact hu (by simp [testRow,hn])

def paint (e : I × Vertex ≃ Fin n) (i : I) (x : Row) (a : BitString n) : BitString n :=
  fun l => if (e.symm l).1 = i then x (e.symm l).2 else a l

@[simp] theorem paint_apply (e : I × Vertex ≃ Fin n) (i : I) (x : Row) (a : BitString n)
    (j : I) (v : Vertex) : paint e i x a (e (j,v)) = if j = i then x v else a (e (j,v)) := by
  simp [paint]

theorem paint_combined {a : BitString n} (ha : combined e.toEmbedding a = false)
    (i : I) (x : Row) : combined e.toEmbedding (paint e i x a) = seven x := by
  rw [combined,decide_eq_false_iff_not] at ha
  apply Bool.eq_iff_iff.mpr
  rw [combined,decide_eq_true_iff]
  constructor
  · rintro ⟨j,hj⟩
    by_cases he : j = i
    · subst j
      simpa using hj
    exact (ha ⟨j,by simpa [he] using hj⟩).elim
  exact fun h => ⟨i,by simpa using h⟩

theorem paint_witness {a : BitString n} (ha : combined e.toEmbedding a = false)
    (i : I) {v : Vertex} {x y : Row} (h : seven x ≠ seven y)
    (hu : ∀ l, x l ≠ y l → l = v) :
    combined e.toEmbedding (paint e i x a) ≠ combined e.toEmbedding (paint e i y a) ∧
    ∀ l, paint e i x a l ≠ paint e i y a l → l = e (i,v) := by
  rw [paint_combined ha,paint_combined ha]
  refine ⟨h,?_⟩
  intro l
  obtain ⟨⟨j,u⟩,rfl⟩ := e.surjective l
  by_cases he : j = i
  · subst j
    simp
    exact hu u
  simp [he]

theorem block_stable (e : I × Vertex ≃ Fin n) (j : I) (u : Vertex) (hu : u ≠ 6) :
    Stable (combined e.toEmbedding) (e (j,u)) := by
  intro l hl b
  obtain ⟨⟨i,v⟩,rfl⟩ := e.surjective l
  by_cases he : i = j
  · subst j
    have hh : v ≠ u := fun h => hl (by rw [h])
    obtain ⟨x,y,hx,hv,h₁,h₂⟩ := seven_stable _ hu v hh b
    obtain ⟨h₃,h₄⟩ := paint_witness (e:=e) (combined_zero _) i hx hv
    exact ⟨_,_,h₃,h₄,by simp [h₁],by simp [h₂]⟩
  let a := if b then point (e (j,u)) else ground n
  have ha : combined e.toEmbedding a = false := by
    unfold a
    split
    · exact (combined_reads _).point (j,u)
    exact combined_zero _
  obtain ⟨w,hv,_⟩ := escaping_neighbor v v
  have hh : seven (pair v w) ≠ seven (unit w) := by
    unfold Edge at hv
    rw [seven_unit,hv]
    decide
  obtain ⟨h₃,h₄⟩ := paint_witness ha i (v:=v) hh (by
    intro l hl
    by_contra hn
    exact hl (by simp [pair,unit,hn]))
  have hb : a (e (j,u)) = b := by cases b <;> simp [a,point,ground]
  exact ⟨_,_,h₃,h₄,by simp [Ne.symm he,hb],by simp [Ne.symm he,hb]⟩

def chosen (m : ℕ) : Finset (Fin (m*7)) :=
  (univ ×ˢ (univ.erase (6 : Vertex))).image (layout m)

theorem chosen_card (m : ℕ) : (chosen m).card = 6*m := by
  rw [chosen,card_image_of_injective _ (layout m).injective,card_product,card_univ,
    Fintype.card_fin,show (univ.erase (6:Vertex)).card = 6 by decide,Nat.mul_comm]

theorem chosen_stable (m : ℕ) : ∀ i ∈ chosen m, Stable (target m) i := by
  intro i hi
  obtain ⟨⟨j,u⟩,hj,rfl⟩ := mem_image.mp hi
  exact block_stable finProdFinEquiv j u (mem_erase.mp (mem_product.mp hj).2).1

end QGCT.Gap.PairTests
