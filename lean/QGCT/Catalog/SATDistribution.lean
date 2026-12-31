module

public import QGCT.Catalog.SATMixture
public import QGCT.Catalog.SATScale

/-!
# A uniform distribution on distinct encoded SAT instances

The point-to-word map is injective. Indeed the prefix and suffix
can be recovered separately by their lengths, and evaluating each
against the unit vectors recovers all of its coefficients. Thus
the success count is an ordinary count of erroneous input words.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Parity

open Matrix

variable {q : ℕ}

def exam (d p q : ℕ) : Finset (List Bool) := univ.image (@input d p q)

theorem target_eq (p q : ℕ) (z : Point d) :
    MultiTapeTM.indicator sat.language (input p q z) = target z := by
  have h : word p q z.1 z.2 ∈ (sat.language : Set (List Bool)) ↔ z.1 ⬝ᵥ z.2 = true :=
    word_sat p q z.1 z.2
  unfold MultiTapeTM.indicator input target
  split
  · rename_i hu
    exact (h.mp hu).symm
  rename_i hu
  exact (Bool.eq_false_iff.mpr (mt h.mpr hu)).symm

theorem input_injective (d p q : ℕ) : Function.Injective (@input d p q) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  change word p q x y = word p q u v at he
  have hx := congrArg (List.take (leftSize d)) he
  unfold word at hx he
  have ha (z : BitString d) : (encCNF (chain z)).length = leftSize d := chain_length z
  rw [List.append_assoc,List.append_assoc,List.take_left' (ha _),List.take_left' (ha _)] at hx
  rw [hx] at he
  have hy := List.append_cancel_left he
  apply Prod.ext
  · funext i
    let t : BitString d := Pi.single i 1
    have hh : input p q (x,t) = input p q (u,t) := by simp only [input,word,hx]
    have hv := (target_eq p q (x,t)).symm.trans
      ((congrArg (MultiTapeTM.indicator sat.language) hh).trans (target_eq p q (u,t)))
    simpa only [target,t,dotProduct_single,mul_one] using hv
  funext i
  let t : BitString d := Pi.single i 1
  have hh : input p q (t,y) = input p q (t,v) := by simp only [input,word,hy]
  have hv := (target_eq p q (t,y)).symm.trans
    ((congrArg (MultiTapeTM.indicator sat.language) hh).trans (target_eq p q (t,v)))
  simpa only [target,t,single_dotProduct,one_mul] using hv

theorem exam_card (d p q : ℕ) : (exam d p q).card = 2^d * 2^d := by
  rw [exam,card_image_of_injective _ (input_injective _ _ _)]
  simp [Point,BitString]

theorem exam_length {x : List Bool} (hx : x ∈ exam d p q) : x.length = length d p q := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  exact word_length _ _

def outputs (L : Set (List Bool)) (p q : ℕ) (z : Point d) :=
  MultiTapeTM.indicator L (input p q z)

def errors (L : Set (List Bool)) (A : Finset (List Bool)) :=
  A.filter (fun x => MultiTapeTM.indicator L x ≠ MultiTapeTM.indicator sat.language x)

theorem errors_card (L : Set (List Bool)) (d p q : ℕ) :
    (errors L (exam d p q)).card = (missed (@outputs d L p q)).card := by
  have he : errors L (exam d p q) = (missed (@outputs d L p q)).image (input p q) := by
    ext x
    simp only [errors,exam,missed,mem_filter,mem_image,mem_univ,true_and,outputs]
    constructor
    · rintro ⟨⟨i,rfl⟩,hi⟩
      rw [target_eq] at hi
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,rfl⟩,by rw [target_eq]; exact (mem_filter.mp hi).2⟩
  rw [he,card_image_of_injective _ (input_injective _ _ _)]

theorem price_bound {L : Set (List Bool)} (hd : 16 ≤ d)
    (he : 3*(errors L (exam d p q)).card ≤ (exam d p q).card) :
    gapLength p q*d ≤ 8 * price L (length d p q) := by
  obtain ⟨k,Q,hQ,M,T,S,hM,hc⟩ := price_le.mp (le_refl (price L (length d p q)))
  have hf : Panel M p q (@outputs d L p q) T S := fun z => hM _ (word_length z.1 z.2)
  rw [errors_card,exam,card_image_of_injective _ (input_injective _ _ _),card_univ] at he
  exact (hf.product hd he).trans (Nat.mul_le_mul_left _ hc)

end Parity

end QGCT.Catalog.Split
