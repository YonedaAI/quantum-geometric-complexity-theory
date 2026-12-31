module

public import QGCT.Quantum.CommunicationEncoding
public import QGCT.BooleanSemantics.Rectangles

/-!
# From exact quantum messages to accepting rectangles

The distinct communication rows themselves label a rectangle cover. The
rank-packing theorem bounds their number even with arbitrary prior entanglement.
This transfers the existing fooling-set bounds for cycle predicates.
-/

@[expose] public section

noncomputable section

open Cslib Equiv Finset
open QGCT.BooleanSemantics

namespace QGCT.Quantum

variable {n m b : ℕ}

/-- The two parties receive exactly their own coordinates of a bit string. -/
def splitRelation (D : Finset (Fin n)) (f : BooleanFunction n)
    (x : ↥D → Bool) (y : ↥(Dᶜ) → Bool) : Bool :=
  f (fun i => if h : i ∈ D then x ⟨i, h⟩ else y ⟨i, mem_compl.mpr h⟩)

lemma splitRelation_mix (D : Finset (Fin n)) (f : BooleanFunction n) (x y : BitString n) :
    splitRelation D f (fun i => x i) (fun i => y i) = f (mix D x y) := by
  rfl

theorem row_range_cover (D : Finset (Fin n)) (f : BooleanFunction n) :
    RectangleCover D f (Set.range (splitRelation D f)) := by
  apply RectangleCover.of_local
    (fun (r : Set.range (splitRelation D f)) x => splitRelation D f x = r.val)
    (fun r y => r.val y = true)
  intro x
  have h : splitRelation D f (fun i => x i) (fun i => x i) = f x := by
    have hx : mix D x x = x := by funext i; simp [mix]
    exact (splitRelation_mix D f x x).trans (congrArg f hx)
  constructor
  · intro hx
    exact ⟨Set.rangeFactorization (splitRelation D f) (fun i => x i), rfl, h.trans hx⟩
  · rintro ⟨r, hr, hr'⟩
    rw [← h, hr]
    exact hr'

variable {A M B : Type*} [Fintype A] [Fintype M] [Fintype B] [DecidableEq M] [DecidableEq B]

/-- A one-way protocol for a fixed partition of the input. -/
abbrev SplitProtocol (D : Finset (Fin n)) (A M B : Type*) [Fintype A] [Fintype M] [Fintype B]
    [DecidableEq M] [DecidableEq B] := OneWay (↥D → Bool) (↥(Dᶜ) → Bool) A M B

theorem split_row_packing {D : Finset (Fin n)} {f : BooleanFunction n}
    {P : SplitProtocol D A M B} (hP : P.Exact (splitRelation D f)) :
    Fintype.card (Set.range (splitRelation D f)) ≤
      min (Fintype.card M ^ 2) (Fintype.card M * Fintype.card B) := by
  let row := splitRelation D f
  have hs (r : Set.range row) : ∃ x, row x = r.val := r.property
  choose x hx using hs
  apply hP.row_packing x
  intro i j hij
  exact Subtype.ext ((hx i).symm.trans (hij.trans (hx j)))

/-- Block signatures give a lower bound for any arc partition and any
predicate between exact-cycle recognition and Hamiltonian existence. -/
theorem cycle_block_message_bound {D : Finset (Fin (m * m))}
    {f : BooleanFunction (m * m)} {P : SplitProtocol D A M B}
    (hP : P.Exact (splitRelation D f)) (hf : CycleSandwich f)
    {I : Type*} [Fintype I] (C : I → Perm (Fin m))
    (hC : ∀ i, (C i).IsCycleOn Set.univ)
    (hinj : Function.Injective (fun i => blocks D (C i))) :
    Fintype.card I ≤ min (Fintype.card M ^ 2) (Fintype.card M * Fintype.card B) :=
  ((row_range_cover D f).blocks_le hf C hC hinj).trans (split_row_packing hP)

theorem cycle_row_message_bound {S : Finset (Fin m)}
    {f : BooleanFunction (m * m)} {P : SplitProtocol (rowSplit S) A M B}
    (hP : P.Exact (splitRelation (rowSplit S) f)) (hf : CycleSandwich f) :
    m.choose S.card - 1 ≤ min (Fintype.card M ^ 2) (Fintype.card M * Fintype.card B) :=
  ((row_range_cover (rowSplit S) f).row_choose_le hf).trans (split_row_packing hP)

/-- With arbitrary shared entanglement a qubit message contributes at most
two bits to the exact one-way row count. -/
theorem cycle_balanced_qubits {S : Finset (Fin (2 * n))}
    {f : BooleanFunction ((2 * n) * (2 * n))}
    {P : SplitProtocol (rowSplit S) A (BitString b) B}
    (hP : P.Exact (splitRelation (rowSplit S) f)) (hf : CycleSandwich f) (hS : S.card = n) :
    2 * n ≤ 2 * b + 2 + Nat.clog 2 n / 2 := by
  apply bits_of_centralBinom_le
  have h := (cycle_row_message_bound hP hf).trans (min_le_left _ _)
  rw [hS] at h
  simpa [BitString, Fintype.card_fun, Nat.centralBinom_eq_two_mul_choose, ← pow_mul,
    mul_comm b 2] using h

/-- Without a private share, the full classical bit lower bound survives. -/
theorem cycle_balanced_unassisted_qubits {S : Finset (Fin (2 * n))}
    {f : BooleanFunction ((2 * n) * (2 * n))}
    {P : SplitProtocol (rowSplit S) A (BitString b) Unit}
    (hP : P.Exact (splitRelation (rowSplit S) f)) (hf : CycleSandwich f) (hS : S.card = n) :
    2 * n ≤ b + 2 + Nat.clog 2 n / 2 := by
  apply bits_of_centralBinom_le
  have h := (cycle_row_message_bound hP hf).trans (min_le_right _ _)
  rw [hS] at h
  simpa [BitString, Fintype.card_fun, Nat.centralBinom_eq_two_mul_choose] using h

end QGCT.Quantum
