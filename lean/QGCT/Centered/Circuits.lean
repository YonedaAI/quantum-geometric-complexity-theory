module

public import QGCT.Centered.Universal
public import QGCT.Goals

/-!
# Exact shared Boolean circuit prices as changes in arithmetic rank
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Centered

open Cslib Cslib.Complexity Cslib.Encoding Cslib.Circuits Cslib.Circuits.Boolean
variable {m : ℕ}

def budget (m : ℕ) := Nat.clog 2 ((optimalPrice m).value Set.univ)
def marks (m : ℕ) := Fintype.card (BooleanFunction m)

abbrev Book (m : ℕ) := Stack (BooleanFunction m) (2^budget m) (2^marks m)

def rankCost (B : Book m) (S : Pool m) :=
  charge (a:=budget m) (b:=marks m) B S

theorem price_table (p : Price m) :
    ∃ B : Book m, Realizes B p.value ∧
      ∀ S, rankCost B S = rankCost B ∅ + p.value S := by
  have hz : p.value ∅ = 0 := Nat.eq_zero_of_le_zero
    ((p.mono (Set.empty_subset (inputs m))).trans p.free.le)
  have hb (S : Pool m) : p.value S ≤ 2 ^ budget m :=
    (greatest_price S p).trans (((optimalPrice m).mono (Set.subset_univ S)).trans
      (Nat.le_pow_clog (by decide : 1 < 2) _))
  exact universal p.value p.mono hz hb (show Fintype.card (BooleanFunction m) ≤ marks m from le_rfl)

/-- There is an admissible change of basis at every pool. This prevents an
infimum over an empty set from being interpreted as a free realization. -/
def Feasible (B : Book m) := ∀ S : Pool m, Transport.Counts
  (tagCode (BooleanFunction m) (budget m) (marks m) ∘ source B S ∘ rowCode (budget m) (marks m))
  (tagCode (BooleanFunction m) (budget m) (marks m) ∘ target B S ∘ rowCode (budget m) (marks m))

theorem realized_feasible {B : Book m} {cost : Pool m → ℕ} (h : Realizes B cost) :
    Feasible B := by
  intro S
  obtain ⟨c,_⟩ := h S
  let U := c.rename (rowCode (budget m) (marks m)) (tagCode (BooleanFunction m) (budget m) (marks m))
  exact Transport.counts_iff.mpr ⟨U.move,U.link⟩

/-- The hypotheses are all about the measured ranks. In particular, the
book may charge a nonzero amount at the empty pool. -/
structure Legal (m : ℕ) where
  book : Book m
  exists_map : Feasible book
  mono : Monotone (rankCost book)
  free : rankCost book (inputs m) = rankCost book ∅
  step (S : Pool m) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction m)
    (hv : ∀ i, v i ∈ S) :
    rankCost book (insert (applyGate o v) S) ≤ rankCost book S + 1

def Legal.net (U : Legal m) (S : Pool m) :=
  rankCost U.book S - rankCost U.book ∅

def Legal.price (U : Legal m) : Price m where
  value := U.net
  mono := fun _ _ h => Nat.sub_le_sub_right (U.mono h) _
  free := by simp only [net,U.free,Nat.sub_self]
  step := by
    intro S o v hv
    have hs := U.step S o v hv
    unfold net
    omega

theorem encode_price (p : Price m) :
    ∃ U : Legal m, Realizes U.book p.value ∧ ∀ S, U.net S = p.value S := by
  obtain ⟨B,hB,h⟩ := price_table p
  let U : Legal m :=
    { book := B
      exists_map := realized_feasible hB
      mono := by
        intro S T he
        rw [h S,h T]
        exact Nat.add_le_add_left (p.mono he) _
      free := by rw [h (inputs m),p.free,add_zero]
      step := by
        intro S o v hv
        rw [h (insert _ _),h S,add_assoc]
        exact Nat.add_le_add_left (p.step S o v hv) _ }
  refine ⟨U,hB,fun S => ?_⟩
  change rankCost B S - rankCost B ∅ = p.value S
  rw [h S,Nat.add_sub_cancel_left]

theorem exact_circuits (m : ℕ) :
    ∃ U : Legal m, ∀ f : BooleanFunction m,
      U.net {f} = complexity interpretation (single f) := by
  obtain ⟨U,_,hu⟩ := encode_price (optimalPrice m)
  exact ⟨U,fun f => (hu {f}).trans (optimalPrice_singleton f)⟩

theorem bounded (U : Legal m) (f : BooleanFunction m) :
    U.net {f} ≤ complexity interpretation (single f) :=
  U.price.circuit_bound f
end QGCT.Centered
