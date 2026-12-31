module

public import QGCT.Catalog.Tree

/-!
# Supplying the leaves with Boolean minterms

Testing the first t+4 inputs supplies exactly the number of disjoint
indicators needed by two height-t trees. A final layer of arbitrary width
g uses the remaining gate budget.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Palette

variable {S : Pool m}

/-- A convenient upper bound on the common source cost. -/
def setup (t : ℕ) := 2^(t+4) * (2*t+9)

theorem indicators {t : ℕ} (h : t + 4 ≤ m) :
    ∃ S : Pool m, poolCost S ≤ setup t ∧ Nonempty (Basis S (seeds t + seeds t)) := by
  have hc : Fintype.card (Fin (seeds t + seeds t)) = Fintype.card (BitString (t+4)) := by
    rw [Fintype.card_fin, seeds_eq]
    simp only [BitString, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.pow_add]
    omega
  let E := Fintype.equivOfCardEq hc
  let f : Fin (seeds t + seeds t) → BooleanFunction m :=
    fun i x => decide ((fun j => x (Fin.castLE h j)) = E i)
  have hs (i) : Synthesis interpretation (inputs m) {f i} (2*t+9) :=
    (synthesis_minterm (Fin.castLE h) (E i)).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hh := Synthesis.family f (fun _ => 2*t+9) hs
  obtain ⟨_,p,hp,_,hu⟩ := hh 0 .empty (inputs_subset_available _)
  have he (i j) (x : BitString m) (hi : f i x = true) (hj : f j x = true) : i = j :=
    E.injective ((of_decide_eq_true hi).symm.trans (of_decide_eq_true hj))
  refine ⟨Set.range f,(poolCost_le p hu).trans (hp.trans ?_),
    ⟨⟨f, fun i => ⟨i,rfl⟩, ?_, he⟩⟩⟩
  · have hid : seeds t + seeds t = 2^(t+4) := by
      simpa [BitString,Fintype.card_fun] using hc
    simp [setup,hid]
  intro i j hij
  let x := Function.extend (Fin.castLE h) (E i) (fun _ => false)
  have hi : f i x = true := by
    apply decide_eq_true
    exact funext ((Fin.castLE_injective h).extend_apply (E i) (fun _ => false))
  exact he i j x hi (hij ▸ hi)

/-- Count histories with an arbitrary final menu size, allowing the
preparation cost to be any certified upper bound. -/
theorem filling {t s : ℕ} (A : Basis S (seeds t + seeds t)) (hs : poolCost S ≤ s)
    (ha : s + 4 * level t ≤ r) (hb : 2*r ≤ (level t)^2) :
    ((level t)^2)^(r-s) ≤ Fintype.card (Peak m r) * (m+r)^(r-s) * 2^(36 * level t + r) := by
  obtain ⟨P,Q,hp,hq,hd,_⟩ := halves (tree S t) A
  let g := r - s - (P.cost + Q.cost)
  have hg : g ≤ r := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hcost : (P.merge Q g hd).cost = r - s := by
    rw [cost_merge]
    have := hp.small
    have := hq.small
    unfold g
    omega
  have hu := combine hp hq hd ((Nat.mul_le_mul_left 2 hg).trans hb)
  rw [hcost] at hu
  refine hu.trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hg _)))
  have he := (P.merge Q g hd).history_bound (r := r) (by rw [hcost]; omega)
  rwa [hcost] at he

theorem tree_lower {t : ℕ} (hm : t + 4 ≤ m)
    (ha : setup t + 4 * level t ≤ r) (hb : 2*r ≤ (level t)^2) :
    ((level t)^2)^(r-setup t) ≤
      Fintype.card (Peak m r) * (m+r)^(r-setup t) * 2^(36 * level t + r) := by
  obtain ⟨S,hs,⟨A⟩⟩ := indicators hm
  exact filling A hs ha hb

end Palette

end QGCT.Catalog
