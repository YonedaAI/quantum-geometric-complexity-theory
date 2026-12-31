module

public import QGCT.Quantum.UniversalBad

/-!
# Existence of a sparse small-set expander
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open scoped Classical

variable {n m k s d : ℕ}

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def Expands (f : Stubs X → Y) :=
  ∀ S : Finset X, 0 < S.card → 2000*S.card ≤ Fintype.card X →
    5*S.card < ((incident S).image f).card

theorem sparse (hn : Fintype.card X = 2*Fintype.card Y) (hy : 0 < Fintype.card Y) :
    ∃ f : Stubs X → Y, Expands f := by
  let q := Fintype.card X / 2000
  let C := Fintype.card (Stubs X → Y)
  let B (t : ℕ) := bad X Y (t+1)
  have ht (t) (e : t ∈ range q) : ((B t).card : ℝ) ≤ ((1:ℝ)/4)^(t+1)*C := by
    have h : t+1 ≤ q := mem_range.mp e
    have hd := (Nat.le_div_iff_mul_le (by decide : 0 < 2000)).mp h
    exact bad_bound (by omega) hn (by omega)
  have hh : (((range q).biUnion B).card : ℝ) ≤ ∑ t ∈ range q, ((B t).card : ℝ) :=
    by exact_mod_cast (card_biUnion_le (s:=range q) (t:=B))
  have hp : 0 < (C:ℝ) := by unfold C;rw [Fintype.card_fun,Nat.cast_pow];positivity
  have hc : ((range q).biUnion B).card < C := by
    have hu := hh.trans (sum_le_sum ht)
    rw [← sum_mul] at hu
    exact_mod_cast hu.trans_lt (by simpa using mul_lt_mul_of_pos_right (quarter_tail q) hp :
      (∑ t ∈ range q, ((1:ℝ)/4)^(t+1)) * C < C)
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card
    (show ((range q).biUnion B).card < (univ : Finset (Stubs X → Y)).card from
      by rw [card_univ]; exact hc)
  refine ⟨f,?_⟩
  intro S hs hd
  by_contra! he
  obtain ⟨T,hT,_,hcard⟩ := exists_subsuperset_card_eq (subset_univ _) he
    (by rw [card_univ];omega)
  have hq : S.card ≤ q := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  apply hf
  refine mem_biUnion.mpr ⟨S.card-1,mem_range.mpr (by omega),?_⟩
  unfold B
  rw [Nat.sub_add_cancel hs]
  exact mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
    mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨subset_univ _,hcard⟩,
      maps_iff.mpr (fun _ e => hT (mem_image_of_mem _ e))⟩⟩


end QGCT.Quantum.Universal
