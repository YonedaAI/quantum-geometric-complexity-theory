module

public import QGCT.Catalog.ShannonWindow
public import QGCT.Catalog.Auxiliary
public import QGCT.Voting.Sources

/-!
# Many distinct functions below a common gate budget

Fix k input bits as a prefix. Choose arbitrary independent subfunctions
for all but one prefix value and set the remaining value to zero. The
function count is a power of two with a factor 1−2⁻ᵏ in its exponent.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Sparse

variable {n : ℕ}

/-- Name one fewer prefix than the number available. -/
def nameBits (k : ℕ) : Fin (2^k-1) ↪ BitString k :=
  let e := Fintype.equivFinOfCardEq (show Fintype.card (BitString k) = 2^k by
    simp [BitString])
  ⟨fun i => e.symm (i.castLE (Nat.sub_le _ _)),fun i j h =>
    Fin.ext (congrArg (fun u : Fin (2^k) => u.val) (e.symm.injective h))⟩

def front (x : BitString (k+n)) : BitString k := fun i => x (Fin.castAdd n i)

def back (x : BitString (k+n)) : BitString n := fun i => x (Fin.natAdd k i)

def assemble (T : Fin (2^k-1) → BooleanFunction n) : BooleanFunction (k+n) :=
  fun x => decide (∃ i, front x = nameBits k i ∧ T i (back x) = true)

theorem portion (T : Fin (2^k-1) → BooleanFunction n) (i : Fin (2^k-1)) (y : BitString n) :
    assemble T (Fin.append (nameBits k i) y) = T i y := by
  apply Bool.eq_iff_iff.mpr
  have hl : front (Fin.append (nameBits k i) y) = nameBits k i :=
    funext fun t => Fin.append_left _ _ t
  have hr : back (Fin.append (nameBits k i) y) = y :=
    funext fun t => Fin.append_right _ _ t
  simp [assemble,hl,hr]

theorem assemble_injective : Function.Injective (assemble (k := k) (n := n)) := by
  intro T U h
  funext i y
  rw [← portion T,← portion U,h]

theorem suffix_cost (k : ℕ) (f : BooleanFunction n) :
    poolCost {f ∘ back (k := k)} ≤ budget n := by
  have hi : Auxiliary.restrict (back (k := k) (n := n)) (inputs n) ⊆ inputs (k+n) := by
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨Fin.natAdd k i,rfl⟩
  have hz := Nat.eq_zero_of_le_zero (((optimalPrice (k+n)).mono hi).trans
    (optimalPrice _).free.le)
  have hs := greatest_price {f} (Auxiliary.pull _ _ hz)
  change poolCost (Auxiliary.restrict _ {f}) ≤ _ at hs
  rw [Auxiliary.restrict_singleton] at hs
  exact hs.trans ((optimalPrice_singleton _).le.trans (charge f))

def threshold (k n : ℕ) := (2^k-1)*(budget n + 2*k+3)+1

theorem assemble_synthesis (T : Fin (2^k-1) → BooleanFunction n) :
    Synthesis interpretation (inputs (k+n)) {assemble T} (threshold k n) := by
  let F (i : Fin (2^k-1)) : BooleanFunction (k+n) :=
    fun x => decide (front x = nameBits k i) && T i (back x)
  have hs (i) : Synthesis interpretation (inputs (k+n)) {F i} (budget n+2*k+2) := by
    have ht : Synthesis interpretation (inputs (k+n)) {T i ∘ back (k := k)} (budget n) :=
      (Voting.pool_synthesis _ _).mono Set.Subset.rfl Set.Subset.rfl (suffix_cost k _)
    exact ((synthesis_minterm (Fin.castAdd n) (nameBits k i)).and ht).mono
      Set.Subset.rfl Set.Subset.rfl (by omega)
  have hu := Synthesis.exists_mem Finset.univ F (fun _ => budget n+2*k+2) (fun i _ => hs i)
  unfold assemble
  simpa [F,threshold,Nat.add_assoc] using hu

theorem assemble_cost (T : Fin (2^k-1) → BooleanFunction n) :
    complexity interpretation (single (assemble T)) ≤ threshold k n := by
  obtain ⟨C,hC,hc⟩ := (assemble_synthesis T).exists_circuit
  exact (complexity_le_of_computes C hC).trans hc

theorem many_easy (k n : ℕ) :
    2 ^ ((2^k-1)*2^n) ≤
      Fintype.card {f : BooleanFunction (k+n) //
        complexity interpretation (single f) ≤ threshold k n} := by
  let U (T : Fin (2^k-1) → BooleanFunction n) :
      {f : BooleanFunction (k+n) // complexity interpretation (single f) ≤ threshold k n} :=
    ⟨assemble T,assemble_cost T⟩
  have hi : Function.Injective U := fun _ _ h => assemble_injective (congrArg Subtype.val h)
  have hc := Fintype.card_le_of_injective U hi
  rw [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card,
    show Nat.card (BooleanFunction n) = 2^(2^n) by
      simp [BooleanFunction,BitString,Nat.card_eq_fintype_card],← Nat.pow_mul,Nat.mul_comm] at hc
  exact hc

end Sparse

end QGCT.Catalog
