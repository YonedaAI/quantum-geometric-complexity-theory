module

public import QGCT.Quantum.SatTraceCertificate

/-!
# An unconditional semantic tradeoff for every finite shared NNF
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

variable {S T U : Block n k} {s t : Signs n k} {x y : BitString n}
    {X : Finset (BitString n)} {I : Type}

variable {N : Type} {C : NNF (Fin (width p)) N}
    {v l r : N} {z : Wire n k}

/-- A true node with a balanced support can certify acceptance together
with an arbitrary set of other signs, sharing at most m signs with that set. -/
def Cheap (p : Program signature n k) (C : NNF (Fin (width p)) N)
    (d m : ℕ) (x : BitString n) :=
  ∃ v S, Balanced d (scope p C v) ∧ value p C v (trace p x) = true ∧
    Forces p C x v S ∧ (scope p C v ∩ S).card ≤ m

def covered (p : Program signature n k) (C : NNF (Fin (width p)) N) (d m : ℕ) :=
  univ.filter (Cheap p C d m)

lemma covered_card [Fintype N] (h : Overlap p) (C : NNF (Fin (width p)) N)
    (d m : ℕ) :
    (covered p C d m).card ≤ C.size * (2^(n-d) * (small (Wire n k) m).card) := by
  let X := fun v => univ.filter fun x =>
    ∃ S, Balanced d (scope p C v) ∧ value p C v (trace p x) = true ∧
      Forces p C x v S ∧ (scope p C v ∩ S).card ≤ m
  have he : covered p C d m ⊆ univ.biUnion X := by
    intro x hx
    obtain ⟨i,hi⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine ((card_le_card he).trans card_biUnion_le).trans ?_
  rw [NNF.size,← card_univ,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun v _ => ?_
  by_cases hb : Balanced d (scope p C v)
  · refine one_class_bound h hb (value p C v ∘ trace p) (trace p) true ?_
    intro x hx
    obtain ⟨_,_,hv,hf,hm⟩ := (mem_filter.mp hx).2
    exact ⟨to_classified (local_value C v) (hf.context hv hm),hv⟩
  have hx : X v = ∅ := by ext;simp [X,hb]
  rw [hx,card_empty]
  exact Nat.zero_le _

theorem cheap_bound [Fintype N] (h : Overlap p) (hd : d ≤ n)
    (hc : ∀ x, Cheap p C d m x) :
    2^d ≤ C.size * (small (Wire n k) m).card := by
  have hu : covered p C d m = univ :=
    eq_univ_of_forall fun x => mem_filter.mpr ⟨mem_univ _,hc x⟩
  have hs := covered_card h C d m
  rw [hu,card_univ,words,Nat.mul_left_comm] at hs
  apply le_of_mul_le_mul_left _ (show 0 < 2^(n-d) by positivity)
  rw [← pow_add,Nat.sub_add_cancel hd]
  exact hs

variable {q : Program signature (288*m) k} {D : NNF (Fin (width q)) N}

/-- In an unrestricted NNF with s nodes, at most an s·2^(-53m) fraction
of the accepted traces can use even one such context, chosen adaptively. -/
theorem Good.covered_bound [Fintype N] (h : Good m q) (D : NNF (Fin (width q)) N) :
    (covered q D (96*m) m).card * 2^(53*m) ≤ D.size * 2^(288*m) := by
  have hs := (covered_card h.2 D (96*m) m).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.patches))
  refine (Nat.mul_le_mul_right _ hs).trans_eq ?_
  rw [Nat.mul_assoc,← pow_add,← pow_add]
  congr 2
  omega

theorem Good.nodes [Fintype N] (h : Good m q)
    (hc : ∀ x, Cheap q D (96*m) m x) :
    2^(53*m) ≤ D.size := by
  have hu : covered q D (96*m) m = univ :=
    eq_univ_of_forall fun x => mem_filter.mpr ⟨mem_univ _,hc x⟩
  have hs := h.covered_bound D
  rw [hu,card_univ,words,Nat.mul_comm] at hs
  exact le_of_mul_le_mul_right hs (by positivity)

end QGCT.Quantum.SatTrace
