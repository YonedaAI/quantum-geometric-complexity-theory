module

public import QGCT.Cycles.SatAnchorLayout

/-!
# Disjoint sets of raw input positions reading each control
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Anchor

open Cslib.Logic.PL
open QGCT.Catalog.Split (atom concat atom_length)
variable {B D : Description}

def reads (k p j : ℕ) :=
  ∃ y z : List Bool, z.length = k ∧ (pack y z)[p]? ≠ (pack y (flip j z))[p]?

theorem getD_flip (z : List Bool) {j i : ℕ} (hi : j ≠ i) :
    (flip j z).getD i false = z.getD i false := by
  simp [flip,List.getD_eq_getElem?_getD,hi]

theorem rewrite_index (z : List Bool) {j i : ℕ}
    (h : z.getD i false ≠ (flip j z).getD i false) : j = i :=
  by_contra fun hn => h (getD_flip z hn).symm

theorem read_dependency {k p j : ℕ} (h : reads k p j) :
    j < k ∧ ∃ f : Bool → Option Bool, Function.Injective f ∧
      ∀ y z, z.length = k → (pack y z)[p]? = f (z.getD j false) := by
  obtain ⟨y,z,hz,hn⟩ := h
  have he : (flip j z).length = k := (flip_length ..).trans hz
  rcases local_pack k p with h|⟨i,hi,f,hf⟩
  · exact (hn (h _ _ _ hz he)).elim
  rw [hf _ _ hz,hf _ _ he] at hn
  have hij := rewrite_index z (j := j) (i := i) (fun h => hn (congrArg f h))
  subst i
  refine ⟨hi,f,?_,hf⟩
  have hft : f false ≠ f true := by
    intro ho
    exact hn (by cases z.getD j false <;> cases (flip j z).getD j false <;> simp [ho])
  intro b c he
  cases b <;> cases c <;> grind

theorem read_bit {k p j : ℕ} (h : reads k p j) (y y' z z' : List Bool)
    (hz : z.length = k) (hz' : z'.length = k) (he : (pack y z)[p]? = (pack y' z')[p]?) :
    z.getD j false = z'.getD j false := by
  obtain ⟨_,_,hf,heq⟩ := read_dependency h
  rw [heq _ _ hz,heq _ _ hz'] at he
  exact hf he

theorem disjoint_reads {k p i j : ℕ} (hi : reads k p i) (hj : reads k p j) : i = j := by
  obtain ⟨y,z,hz,hn⟩ := hi
  obtain ⟨_,_,_,hf⟩ := read_dependency hj
  rw [hf _ _ hz,hf _ _ ((flip_length ..).trans hz)] at hn
  exact rewrite_index z (fun he => hn (congrArg _ he))

theorem read_exists {k j : ℕ} (hj : j < k) :
    ∃ p : Fin (width k), reads k p.val j := by
  let z := List.replicate k false
  have hz : z.length = k := List.length_replicate
  have he : z ≠ flip j z := by
    intro h
    have hp := (congrArg parityBit h).trans (flip_parity _ _ (hj.trans_eq hz.symm))
    cases hp' : parityBit z <;> simp [hp'] at hp
  have hn : pack z z ≠ pack z (flip j z) := fun h => he ((pack_injective ..).mp h).2
  by_contra h
  apply hn
  apply List.ext_getElem?
  intro i
  by_cases hp : i < width k
  · exact by_contra fun hb => h ⟨⟨i,hp⟩,z,z,hz,hb⟩
  have h₁ : (pack z z).length ≤ i := by rw [shape _ _ rfl,hz]; omega
  have h₂ : (pack z (flip j z)).length ≤ i := by rw [shape _ _ (flip_length ..),hz]; omega
  rw [List.getElem?_eq_none h₁,List.getElem?_eq_none h₂]

def covers (n : ℕ) (S : Finset (Fin n)) :=
  ∀ j < count n, ∃ p ∈ S, reads (count n) p.val j

theorem width_lower {S : Finset (Fin n)} (h : covers n S) : count n ≤ S.card := by
  have ha (j : Fin (count n)) : ∃ p : S, reads (count n) p.val.val j.val := by
    obtain ⟨p,hp,h⟩ := h j j.isLt
    exact ⟨⟨p,hp⟩,h⟩
  choose f hf using ha
  have hi : Function.Injective f := by
    intro i j he
    have h := hf i
    rw [he] at h
    exact Fin.ext (disjoint_reads h (hf j))
  simpa using Fintype.card_le_of_injective _ hi

theorem exact_cover (k : ℕ) :
    ∃ S : Finset (Fin (width k)), S.card = k ∧ covers (width k) S := by
  choose f hf using (fun j : Fin k => read_exists j.isLt)
  let S := univ.image f
  have hs : covers (width k) S := by
    unfold covers
    rw [count_width]
    intro j hj
    exact ⟨f ⟨j,hj⟩,mem_image_of_mem _ (mem_univ _),hf _⟩
  have hlo := width_lower hs
  rw [count_width] at hlo
  exact ⟨S,le_antisymm (by simpa using (card_image_le (f := f) (s := univ))) hlo,hs⟩

end Anchor

end PrefixGeometry

end QGCT.Cycles
