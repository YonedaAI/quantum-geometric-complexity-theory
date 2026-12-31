module

public import QGCT.Masking.QueryCycleXor

/-!
# Exact rank and detection criteria for unpadded raw local powers

The rank increase on inserting x is equivalent to one-sided
coherent detection of at least one of its c-fold XOR rows. Once
the query order reaches the description length of the family,
detection becomes ordinary nonmembership of one such row.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.Cycles

open Witness Fingerprint PlaceGram

variable {n c q k : ℕ} {F G : Finset (BooleanFunction n)} {x : BooleanFunction n}

def family (F : Finset (BooleanFunction n)) (c : ℕ) :=
  F.biUnion fun f => univ.image (row f c)

theorem mem_family : x ∈ family F c ↔ ∃ f ∈ F, ∃ a, row f c a = x := by
  simp [family]

theorem family_mono (h : F ⊆ G) : family F c ⊆ family G c := by
  intro y hy
  obtain ⟨f,hf,ha⟩ := mem_family.mp hy
  exact mem_family.mpr ⟨f,h hf,ha⟩

theorem family_card (F : Finset (BooleanFunction n)) (c : ℕ) :
    #(family F c) ≤ #F * 2^(n*c) := by
  apply card_biUnion_le.trans
  apply le_trans (sum_le_sum (fun _ _ => card_image_le))
  simp [BitString,pow_mul]

theorem family_rank (F : Finset (BooleanFunction n)) (c q : ℕ) :
    (Witness.gram (power n c q) F).rank = Module.finrank ℂ (space (family F c) q) := by
  have he (f : F) (a : Fin c → BitString n) :
      (columns translates c q F).col (f,a) = column q (row f.val c a) :=
    funext fun S => (row_parity f.val a S.val).symm
  rw [(power_realized n c q).rank,← Matrix.finrank_span_range_col,space]
  suffices h : Set.range (columns translates c q F).col =
      Set.range (fun f : family F c => column q f.val) by rw [h]
  ext y
  constructor
  · rintro ⟨⟨f,a⟩,rfl⟩
    exact ⟨⟨_,mem_family.mpr ⟨f.val,f.property,a,rfl⟩⟩,(he f a).symm⟩
  rintro ⟨⟨g,hg⟩,rfl⟩
  obtain ⟨f,hf,a,rfl⟩ := mem_family.mp hg
  exact ⟨⟨⟨f,hf⟩,a⟩,he ⟨f,hf⟩ a⟩

def Gains (F : Finset (BooleanFunction n)) (c q : ℕ) (x : BooleanFunction n) : Prop :=
  (Witness.gram (power n c q) F).rank < (Witness.gram (power n c q) (insert x F)).rank

theorem gains_iff : Gains F c q x ↔ ∃ a, Possible (family F c) (row x c a) q := by
  have hm : family F c ⊆ family (insert x F) c := family_mono (subset_insert _ _)
  have hd : Gains F c q x ↔ space (family F c) q < space (family (insert x F) c) q := by
    rw [Gains,family_rank,family_rank]
    exact ⟨fun h => lt_of_le_not_ge (space_mono hm) (fun h' =>
      h.not_ge (Submodule.finrank_mono h')),Submodule.finrank_lt_finrank_of_lt⟩
  rw [hd,strict_iff hm]
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨f,hf,a,rfl⟩ := mem_family.mp hy
    rcases mem_insert.mp hf with rfl|hf
    · exact ⟨a,h⟩
    exact False.elim (h.out (mem_family.mpr ⟨f,hf,a,rfl⟩))
  rintro ⟨a,h⟩
  exact ⟨_,mem_family.mpr ⟨x,mem_insert_self _ _,a,rfl⟩,h⟩

theorem Gains.out (h : Gains F c q x) : x ∉ F := by
  intro hx
  exact (show ¬ Gains F c q x by simp [Gains,insert_eq_of_mem hx]) h

def resolution (n c k : ℕ) := k+n*c+1

theorem Gains.complete (hf : #F ≤ 2^k) (hq : resolution n c k ≤ q) :
    Gains F c q x ↔ ∃ a, row x c a ∉ family F c := by
  rw [gains_iff]
  apply exists_congr
  intro a
  refine ⟨Possible.out,fun h => (queries_iff h).mp ((sparse_upper h ?_).trans hq)⟩
  apply ((family_card F c).trans (Nat.mul_le_mul_right _ hf)).trans_lt
  rw [← pow_add,resolution]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

end Coherent.Cycles

end QGCT.Masking
