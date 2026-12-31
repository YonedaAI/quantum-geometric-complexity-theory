module

public import QGCT.Gap.PairProgram
public import QGCT.Gap.PairProtected

/-!
# Unrestricted binary cost via robust coordinates

Fixing a robust coordinate to either value leaves every
other coordinate essential. Distinct signed operands and
trimming suffice to charge half a gate per robust coordinate
on top of the connectivity bound. Excess fanout above two
incurs the same additional charge.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {p : Program signature n k} {f x y z : Wire n} {D : BitString n → Prop}
  {P : Scheme D} {H : Finset (Fin n)}

def Stable (f : Wire n) (j : Fin n) :=
  ∀ i, i ≠ j → ∀ b, ∃ a c : BitString n,
    f a ≠ f c ∧ (∀ u, a u ≠ c u → u = i) ∧ a j = b ∧ c j = b

theorem stops (hz : z ∈ P.gates) (hy : y ∈ P.args z) : Stops z y := by
  obtain ⟨u,v,_,ha,hh⟩ := P.valid z hz
  rw [ha,mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl
  · exact hh.left
  exact hh.right

theorem protected_inputs (ht : P.Trimmed f) (hh : ∀ j ∈ H, Stable f j) :
    P.Protected (H.image source) := by
  constructor
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_base.mpr ⟨_,rfl⟩
  intro x hx y hy hne u z hc he hv
  obtain ⟨i,rfl⟩ := mem_base.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨b,hb⟩ := stops he.gate hv
  obtain ⟨a,c,ha,hd,hu,hw⟩ := hh _ hj i (fun h => hne (congrArg source h)) b
  exact (hc.step he).root ht (changes hd) ha (hb a c hu hw)

theorem protected_lower (ht : P.Used f) (hn : f ∉ base n) (hh : ∀ j ∈ H, Stable f j) :
    2*n + H.card + (∑ x ∈ P.all, P.overload x) ≤ 2*(P.gates.card+1) := by
  have h := (protected_inputs ht.toTrimmed hh).bound ht hn
  rwa [base_card,card_image_of_injective _ injective] at h

theorem vacuous (p : Program signature n k) : Checks (fun _ => False) p := by
  induction p with
  | empty => trivial
  | gate p l ih => exact ⟨ih,fun _ _ h => h.elim⟩

theorem normalized_eq (hl : f (ground n) = false) : normalize f = f := by
  funext a
  simp [normalize,hl]

theorem unrestricted_net (hf : f ∈ available interpretation p)
    (hl : f (ground n) = false) (ha : AllInputs f)
    (hn : f ∉ base n) (hz : f ≠ fun _ => false) (hh : ∀ j ∈ H, Stable f j) :
    ∃ P : Scheme (n:=n) (fun _ => False), P.Used f ∧ P.gates.card ≤ p.cost binaryCost ∧
      2*n + H.card + (∑ x ∈ P.all, P.overload x) ≤ 2*(P.gates.card+1) := by
  have he := normalized_eq hl
  obtain ⟨P,ht,hc⟩ := presentation p (vacuous p) hf (he.symm ▸ hz) (by rwa [he]) (by rwa [he])
  rw [he] at ht
  exact ⟨P,ht,hc,protected_lower ht hn hh⟩

theorem unrestricted (hf : f ∈ available interpretation p)
    (hl : f (ground n) = false) (ha : AllInputs f)
    (hn : f ∉ base n) (hz : f ≠ fun _ => false) (hh : ∀ j ∈ H, Stable f j) :
    2*n + H.card ≤ 2*(p.cost binaryCost+1) := by
  obtain ⟨_,_,hc,hb⟩ := unrestricted_net hf hl ha hn hz hh
  omega

end QGCT.Gap.PairTests
