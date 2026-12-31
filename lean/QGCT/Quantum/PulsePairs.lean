module

public import QGCT.Quantum.PulseColors

/-!
# Only a bounded number of raw pairs have a short common descendant
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Pulse

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo

variable {n r s t h : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g : Fin C.size} {w : Wire n C.size} {x y : BitString n}
    {A B : Finset (Fin n)}

open scoped Classical

variable {J : Type} [Fintype J] {f : BooleanFunction n} {T : Test f J}
    {S : Finset J} {a b : J → Bool}

def short (C : Circuit signature n 1) (r : ℕ) :=
  (univ : Finset (Fin C.size)).biUnion fun g =>
    roots C r (.gate g) ×ˢ roots C r (.gate g)

lemma short_count (C : Circuit signature n 1) (r : ℕ) :
    (short C r).card ≤ C.size*4^r := by
  apply card_biUnion_le.trans
  have h := sum_le_sum (s:=univ) fun g _ =>
    Nat.mul_le_mul (root_count C r (.gate g)) (root_count C r (.gate g))
  simp only [card_product]
  simpa only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← mul_pow,show 2*2=4 by decide] using h

def conflicts (C : Circuit signature n 1) (T : Test f J) (r : ℕ) :=
  (univ : Finset (J × J)).filter fun ij => (T.left ij.1,T.right ij.2) ∈ short C r

lemma conflict_count (C : Circuit signature n 1) (T : Test f J) (r : ℕ)
    (hr : Function.Injective T.right) : (conflicts C T r).card ≤ C.size*4^r := by
  apply le_trans _ (short_count C r)
  exact card_le_card_of_injOn (Prod.map T.left T.right)
    (fun _ h => (mem_filter.mp h).2) ((T.inj.prodMap hr).injOn)

theorem split_of_no_conflict (h : ∀ i ∈ S, ∀ j ∈ S, (i,j) ∉ conflicts C T r) :
    Split C T r S := by
  intro g h₁ h₂
  obtain ⟨_,hi,hg⟩ := h₁
  obtain ⟨_,hj,hg'⟩ := h₂
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hi
  obtain ⟨j,hj',rfl⟩ := mem_image.mp hj
  exact h i hi' j hj' (mem_filter.mpr ⟨mem_univ _,
    mem_biUnion.mpr ⟨g,mem_univ _,mem_product.mpr ⟨hg,hg'⟩⟩⟩)

end QGCT.Quantum.Pulse
