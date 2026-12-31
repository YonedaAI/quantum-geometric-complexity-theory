module

public import QGCT.Catalog.SATPressure

/-!
# Counting actual erroneous SAT words

Every off-diagonal collision supplies two distinct misclassified SAT
yes words. The sample map is injective as a map on ordered pairs,
so the graph estimate counts distinct binary words rather than paths.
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

namespace Errors

variable {I : Type*} (L : I → Set (List Bool)) {A : Finset (Name d)}

def pairs (p b : ℕ) (A : Finset (Name d)) :=
  (A ×ˢ A).filter (fun z => Clash L p b z.1 z.2)

def mistake (p : ℕ) (z : Name d × Name d) := sample p z.1 z.2

def bad (p b : ℕ) (A : Finset (Name d)) : Finset (List Bool) :=
  (pairs L p b A \ A.diag).image (mistake p)

theorem mistake_injective (p : ℕ) : Function.Injective (@mistake d p) := by
  rintro ⟨i,j⟩ ⟨x,y⟩ h
  change sample p i j = sample p x y at h
  have he := congrArg cnfDecoder.decode h
  rw [decoded_sample,decoded_sample] at he
  simp [atom] at he
  exact Prod.ext (number_inj he.1) (number_inj he.2)

theorem mem_bad {x : List Bool} (hx : x ∈ bad L p b A) :
    x.length = span d p ∧ x ∈ sat.language ∧ ∃ a, Cheap (L a) (span d p) b ∧ x ∉ L a := by
  obtain ⟨⟨i,j⟩,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hz
  obtain ⟨hm,a,ha,_,_,he,_⟩ := mem_filter.mp hp
  refine ⟨sample_length _ _ _,(sample_sat p i j).mpr ?_,a,ha,he⟩
  exact fun hij => hn (mem_diag.mpr ⟨(mem_product.mp hm).1,hij⟩)

theorem num_pairs (p b : ℕ) (A : Finset (Name d)) :
    energy (Clash L p b) (fun _ => 1) A = (pairs L p b A).card := by
  simp only [energy,degree,mass,sum_const,smul_eq_mul,Nat.mul_one,Nat.one_mul,pairs,
    card_filter,sum_product]

theorem mistakes (H : Reached L p b A) :
    (bad L p b A).card + A.card = (pairs L p b A).card := by
  have hh : A.diag ⊆ pairs L p b A := by
    rintro ⟨i,j⟩ hij
    have hi : i ∈ A ∧ i = j := mem_diag.mp hij
    obtain ⟨hi,rfl⟩ := hi
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hi⟩,(reached_iff L).mp H i hi⟩
  rw [bad,card_image_of_injective _ (mistake_injective p),← diag_card A]
  exact card_sdiff_add_card_eq_card hh

variable [Fintype I]

theorem tradeoff (H : Reached L p b A) (hb : b < 8*(h*(h-1))) :
    A.card^2 ≤ Fintype.card I * (2^h-1) * ((bad L p b A).card + A.card) := by
  have hu := pressure L (fun _ => 1) H hb
  rw [mistakes L H,← num_pairs]
  simpa only [mass,sum_const,smul_eq_mul,Nat.mul_one] using hu

theorem all_negative (H : Reached L p b (univ : Finset (Name d)))
    (hb : b < 8*(h*(h-1))) :
    ∃ E : Finset (List Bool),
      (∀ x ∈ E, x.length = span d p ∧ x ∈ sat.language ∧
        ∃ a, Cheap (L a) (span d p) b ∧ x ∉ L a) ∧
      (2^d)^2 ≤ Fintype.card I * (2^h-1) * (E.card + 2^d) := by
  exact ⟨bad L p b (univ : Finset (Name d)),fun _ hx => mem_bad L hx,
    by simpa only [card_univ,Fintype.card_fin] using tradeoff L H hb⟩

end Errors

end QGCT.Catalog.Split
