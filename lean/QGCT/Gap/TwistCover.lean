module

public import QGCT.Gap.TwistSharp

/-!
# A signed choice of three arms at each row

The packing labels work for arbitrary choices and arbitrary
polarities, even with repetitions. The reflected recurrence
uses two copies of the next variable and one of the current
variable in the opposite polarity.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Chain

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {r k N : ℕ}

open Lists.Dyadic.Twist

structure Strip (k : ℕ) where
  pick : Cell k → Arm k

namespace Strip

def twisted (o : Mode k) : Strip k where
  pick p := if p.2 = 2 then (p.1.castSucc,o p.1) else (p.1.succ,!o p.1)

variable (D : Strip k)

def low (p : Cell k) : Face (Size k) :=
  ⟨lo p,ltap p,arm (opposite (D.pick p)),by simp [lo,ltap,localAt],
    by simp [lo,localAt,arm],by simp [ltap,localAt,arm]⟩

def high (p : Cell k) : Face (Size k) :=
  ⟨hi p,htap p,arm (D.pick p),by simp [hi,htap,localAt],
    by simp [hi,localAt,arm],by simp [htap,localAt,arm]⟩

def lowTest (p : Cell k) : Face (Size k) :=
  ⟨lo p,arm (opposite (D.pick p)),hub k,by simp [lo,localAt,arm],
    by simp [lo,localAt,hub],by simp [hub,arm]⟩

def highTest (p : Cell k) : Face (Size k) :=
  ⟨hi p,arm (D.pick p),hub k,by simp [hi,localAt,arm],
    by simp [hi,localAt,hub],by simp [hub,arm]⟩

def block : Index k → Face (Size k)
  | .inl i => main i
  | .inr (.inl r) => lower r
  | .inr (.inr (p,j)) => if j = 0 then D.low p else if j = 1 then upperSide p else D.high p

def test : Extra k → Face (Size k)
  | .inl _ => start k
  | .inr (.inl r) => upper r
  | .inr (.inr (p,j)) => if j = 0 then D.lowTest p else if j = 1 then lowerLast p
    else if j = 2 then D.highTest p else upperLast p

def family : Family (Size k) :=
  (univ.image fun i : Index k => (D.block i).triple) ∪
    (univ.image fun i : Extra k => (D.test i).triple)

theorem count : D.family.card ≤ 24*k + 2 := by
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_univ,card_univ,index_size,extra_size]
  omega

theorem included (i : Index k) : (D.block i).triple ∈ D.family :=
  mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

theorem included_test (i : Extra k) : (D.test i).triple ∈ D.family :=
  mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

theorem marked_low (p : Cell k) : Marked Chain.code (bridge p 0) (D.low p) := by
  simp [Marked,Chain.code,low,lo,ltap,localAt,arm,label,localEdge,along]

theorem marked_high (p : Cell k) : Marked Chain.code (bridge p 2) (D.high p) := by
  simp [Marked,Chain.code,high,hi,htap,localAt,arm,label,localEdge,along]

theorem bound : Packing Chain.code D.block D.family := by
  refine ⟨?_,D.included⟩
  rintro (i | r | ⟨p,j⟩)
  · exact marked_main i
  · exact marked_lower r
  fin_cases j
  · exact D.marked_low p
  · exact marked_upperSide p
  exact D.marked_high p

def base := D.family.card + Fintype.card (Index k)

theorem base_le : D.base ≤ 35*k + 3 := by
  rw [base,index_size]
  have := D.count
  omega

theorem payment :
    ∃ p : SubmodPrice (Size k) 1, p.value (outputs D.family) = D.base :=
  D.bound.unit_price

theorem lower_cost (N : ℕ) :
    N*D.base ≤ batchCost (outputs D.family) N := by
  obtain ⟨p,hp⟩ := D.payment
  simpa only [hp,Nat.mul_one] using price_le_batch p Nat.one_pos (outputs D.family) N

end Strip

end QGCT.Gap.Cover.Separate.Chain
