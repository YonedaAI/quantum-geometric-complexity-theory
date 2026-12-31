module

public import QGCT.Uniform.Menu
public import QGCT.Uniform.Amplifier
public import CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.Classes

/-!
# A computable detector for constant advice

Uniformly enumerate exponential-time languages. At each length exchange
one pair of words. Among these languages, compact commutation is precisely
membership in P with a constant number of advice bits.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Encoding Filter QGCT.Uniform.Search
open scoped Classical

namespace QGCT.Uniform.Level

structure Detector extends Quiet where
  preserves : Preserves pair
  loud : ∀ A ∈ EXP encBits, ∀ B ∈ EXP encBits, Disjoint A B → ¬Separates A B →
    ∃ᶠ n in atTop, pair (n,false) ∈ A ∧ pair (n,true) ∈ B

theorem exists_detector : Nonempty Detector := by
  obtain ⟨F,hF,he⟩ := recursivelyPresentable_EXP
  have hf := hF.computable_bool (computable_encProd computable_encUnary
    (show Computable encBits from Computable.id))
  let R : Request := fun z => F (z.1.unpair.1,z.2.1) = true ∧ F (z.1.unpair.2,z.2.2) = true
  have hR : ComputablePred R := by
    have hi : Computable (fun z : ℕ × Edge => z.1.unpair) :=
      Primrec.unpair.to_comp.comp Computable.fst
    exact ForMathlib.ComputablePred.and
      (ComputablePred.eq (hf.comp ((Computable.fst.comp hi).pair
        (Computable.fst.comp Computable.snd))) (Computable.const true))
      (ComputablePred.eq (hf.comp ((Computable.snd.comp hi).pair
        (Computable.snd.comp Computable.snd))) (Computable.const true))
  obtain ⟨S,hp,hs⟩ := conservation hR
  refine ⟨⟨S,hp,?_⟩⟩
  intro A ha B hb hd hn
  rw [he] at ha hb
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  have hr := hs (Nat.pair i j)
  simp only [R,Nat.unpair_pair] at hr
  exact hr (recurrent hd hn)

namespace Detector

variable (U : Detector) {A : Set Word}

theorem oriented_often (ha : A ∈ EXP encBits) (hn : ¬ Advice A) :
    ∃ᶠ n in atTop, oriented U.pair A n :=
  U.loud A ha Aᶜ (compl_mem_EXP ha) disjoint_compl_right (mt advice_iff.mpr hn)

theorem unit (ha : A ∈ EXP encBits) (hn : ¬ Advice A) :
    essential ((detect A).commutator U.pair) = 1 := by
  refine le_antisymm ((essential_le_norm _).trans ((detect A).commutator_norm U.pair))
    (le_of_not_gt fun h => ?_)
  obtain ⟨n,⟨hx,hy⟩,hh⟩ := ((U.oriented_often ha hn).and_eventually
    ((detect A).pairs_of_essential_lt U.pair h)).exists
  simp [detect_value,hx,hy] at hh

theorem classification (ha : A ∈ EXP encBits) :
    Advice A ↔ IsCompactOperator ((detect A).commutator U.pair) := by
  refine ⟨fun h => h.compact U.preserves,fun h => ?_⟩
  by_contra hn
  exact one_ne_zero ((U.unit ha hn).symm.trans ((compact_iff _).mp h))

theorem gap (ha : A ∈ EXP encBits) :
    ¬Advice A ↔ essential ((detect A).commutator U.pair) = 1 := by
  refine ⟨U.unit ha,fun h hn => ?_⟩
  exact one_ne_zero (h.symm.trans ((compact_iff _).mp ((U.classification ha).mp hn)))

end Detector
end QGCT.Uniform.Level
