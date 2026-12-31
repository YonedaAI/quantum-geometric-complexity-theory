module

public import QGCT.Masking.QueryPairsArithmetic

/-!
# When a two-cycle local Gram matrix detects an extra table

The raw Gram rank equals the dimension of the span of all derivative
columns. A new table is detectable when one of its derivatives escapes
that space. This distinguishes a rank gain on adjoining a table from
a rank deficit relative to the entire ambient feature space.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.Pairs

open Witness Fingerprint PlaceGram

variable {n q : ℕ} {F G : Finset (BooleanFunction n)} {x : BooleanFunction n}

def family (F : Finset (BooleanFunction n)) :=
  F.biUnion fun f => (univ : Finset (BitString n × BitString n)).image
    fun ab => pairTable f ab.1 ab.2

theorem mem_family : x ∈ family F ↔ ∃ f ∈ F, ∃ a b, pairTable f a b = x := by
  simp [family]

theorem family_mono (h : F ⊆ G) : family F ⊆ family G := by
  intro y hy
  obtain ⟨f,hf,ha⟩ := mem_family.mp hy
  exact mem_family.mpr ⟨f,h hf,ha⟩

theorem family_card (F : Finset (BooleanFunction n)) : #(family F) ≤ #F * 2^(2*n) := by
  apply card_biUnion_le.trans
  apply le_trans (sum_le_sum (fun _ _ => card_image_le))
  simp [BitString,two_mul,pow_add]

theorem family_span (F : Finset (BooleanFunction n)) (q : ℕ) :
    Submodule.span ℂ (Set.range (columns translates 2 q F).col) = space (family F) q := by
  have he (f : F) (a : Fin 2 → BitString n) :
      (columns translates 2 q F).col (f,a) = column q (pairTable f.val (a 0) (a 1)) := by
    funext S
    change ∏ i : Fin 2, character (translates f.val (a i)) S.val = _
    rw [Fin.prod_univ_two,column,pair_column]
  unfold space
  apply congrArg (Submodule.span ℂ)
  ext y
  constructor
  · rintro ⟨⟨f,a⟩,rfl⟩
    exact ⟨⟨_,mem_family.mpr ⟨f.val,f.property,a 0,a 1,rfl⟩⟩,(he f a).symm⟩
  rintro ⟨⟨g,hg⟩,rfl⟩
  obtain ⟨f,hf,a,b,rfl⟩ := mem_family.mp hg
  exact ⟨⟨⟨f,hf⟩,![a,b]⟩,he ⟨f,hf⟩ ![a,b]⟩

theorem family_rank (F : Finset (BooleanFunction n)) (q : ℕ) :
    (Witness.gram (power n 2 q) F).rank = Module.finrank ℂ (space (family F) q) := by
  rw [(power_realized n 2 q).rank,← Matrix.finrank_span_range_col,family_span]

def Gains (F : Finset (BooleanFunction n)) (q : ℕ) (x : BooleanFunction n) : Prop :=
  (Witness.gram (power n 2 q) F).rank < (Witness.gram (power n 2 q) (insert x F)).rank

theorem gains_iff : Gains F q x ↔ ∃ a b, Possible (family F) (pairTable x a b) q := by
  have hm : family F ⊆ family (insert x F) := family_mono (subset_insert _ _)
  have hd : Gains F q x ↔ space (family F) q < space (family (insert x F)) q := by
    rw [Gains,family_rank,family_rank]
    exact ⟨fun h => lt_of_le_not_ge (space_mono hm) (fun h' =>
      h.not_ge (Submodule.finrank_mono h')),Submodule.finrank_lt_finrank_of_lt⟩
  rw [hd,strict_iff hm]
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨f,hf,a,b,rfl⟩ := mem_family.mp hy
    rcases mem_insert.mp hf with rfl|hf
    · exact ⟨a,b,h⟩
    exact False.elim (h.out (mem_family.mpr ⟨f,hf,a,b,rfl⟩))
  rintro ⟨a,b,h⟩
  exact ⟨_,mem_family.mpr ⟨x,mem_insert_self _ _,a,b,rfl⟩,h⟩

theorem Gains.out (h : Gains F q x) : x ∉ F := by
  intro hx
  exact (show ¬ Gains F q x by simp [Gains,insert_eq_of_mem hx]) h

end Coherent.Pairs

end QGCT.Masking
