module

public import QGCT.Gap.PromiseRigidity

/-!
# Exact change in Markov decrease under an independent toggle

The new Boolean side is monotone, starts false on
an embedded copy of the old cube and ends true.
The maximum chain decrease gains precisely the
old output value at the top.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Promise

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

variable {F : Wire (r+7*m)} {α β : ℝ}
local notation "oneWire" => Cslib.Circuits.single

theorem rank_step {x y a b : Bool} {i j : ℕ}
    (hx : x ≤ y) (hm : i ≤ j) (hh : i = j → a ≤ b) :
    i + (x && a).toNat ≤ j + (y && b).toNat ∧
      (i + (x && a).toNat = j + (y && b).toNat → (x ^^ a) ≤ (y ^^ b)) := by
  have hn : ¬true ≤ false := by decide
  have hy : false ≤ true := by decide
  cases x <;> cases y <;> cases a <;> cases b <;> simp_all <;> try omega
  exact lt_of_le_of_ne hm (fun h => (by decide : ¬true ≤ false) (hh h))

theorem toggle (l : Wire n) (u : BitString n → BitString r)
    (v : BitString r → BitString n) (g : Wire r)
    (hl : Monotone l) (hu : Monotone u) (hv : Monotone v)
    (he : ∀ s, u (v s) = s) (hz : ∀ s, l (v s) = false) (ht : l ⊤ = true)
    (hf : ∀ x, f x = (l x ^^ g (u x))) :
    decrease (oneWire f) = decrease (oneWire g) + (g ⊤).toNat := by
  let R := decreaseTo (oneWire g)
  let S := decreaseTo (oneWire f)
  have hR := isDescentRank_decreaseTo (oneWire g)
  have hS := isDescentRank_decreaseTo (oneWire f)
  have hu' : u ⊤ = ⊤ := top_unique ((he ⊤).symm.le.trans (hu le_top))
  refine le_antisymm ?_ ?_
  · let A := fun x => R (u x) + (l x && g (u x)).toNat
    have step {x y} (hh : x ≤ y) :
        A x ≤ A y ∧ (A x = A y → f x ≤ f y) := by
      rw [hf,hf]
      exact rank_step (hl hh) (hR.monotone (hu hh)) (fun h => hR.preserves_eq (hu hh) h 0)
    refine decrease_le_of_descentRank (rank:=A)
      ⟨fun _ _ h => (step h).1,fun _ _ h he _ => (step h).2 he⟩ ?_
    intro x
    apply (step (show x ≤ ⊤ from le_top)).1.trans
    simpa [A,ht,hu',R] using decreaseTo_le_decrease (oneWire g) (⊤ : BitString r)
  have hh : decrease (oneWire g) ≤ S (v ⊤) := by
    refine decrease_le_of_descentRank (rank:=S ∘ v)
      ⟨fun _ _ h => hS.monotone (hv h),?_⟩ (fun _ => hS.monotone (hv le_top))
    intro x y h hh i
    have hx : f (v x) ≤ f (v y) := hS.preserves_eq (hv h) hh 0
    change g x ≤ g y
    simpa [hf,hz,he] using hx
  have hm : S (v ⊤) ≤ S ⊤ := hS.monotone le_top
  apply le_trans _ (show S ⊤ ≤ decrease (oneWire f) from decreaseTo_le_decrease _ _)
  cases hs : g ⊤
  · exact hh.trans hm
  have hn : S (v ⊤) ≠ S ⊤ := by
    intro hn
    have hh : f (v ⊤) ≤ f ⊤ := hS.preserves_eq le_top hn 0
    exact (by decide : ¬true ≤ false) (by simpa [hf,hz,he,hs,hu',ht] using hh)
  simp only [Bool.toNat_true]
  omega

end QGCT.Gap.PairTests.Isolation.Promise
