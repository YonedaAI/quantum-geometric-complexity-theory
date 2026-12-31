module

public import QGCT.Masking.ScalarBinaryDegree

/-!
# A universal menu of subset queries on a single pool

A degree-2t polynomial which differs on some subset differs on at
least the fraction 2^(-2t) of all subsets. Amplification and counting
over pairs of truth tables select the menu without reference to either
function. A query uses each chosen position exactly once.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Positions

variable {I X : Type*} [Fintype I] [Fintype X] [Nonempty X]

theorem hits_dense {b M : ℕ} (D : I → Finset X) (hb : 0 < b)
    (hi : Fintype.card I < 2^M) :
    ∃ p : Fin M → Fin b → X, ∀ i, Fintype.card X ≤ b*(D i).card →
      ∃ j k, p j k ∈ D i := by
  classical
  let bad (i : I) : Finset (Fin b → X) :=
    if Fintype.card X ≤ b*(D i).card then misses (D i) else ∅
  have he (i : I) : 2*(bad i).card ≤ Fintype.card (Fin b → X) := by
    unfold bad
    split
    next hh =>
      rw [Fintype.card_fun,Fintype.card_fin]
      apply (Nat.mul_le_mul_left _ (misses_bound _)).trans
      exact miss_half (Nat.sub_add_cancel (card_le_univ _)).le hb hh
    simp
  obtain ⟨p,hp⟩ := half_cover bad he hi
  refine ⟨p,fun i hh => ?_⟩
  obtain ⟨j,hj⟩ := hp i
  have hn : p j ∉ misses (D i) := by simpa [bad,hh] using hj
  exact ⟨j,by_contra fun h => hn ((mem_misses _ _).mpr fun k hk => h ⟨k,hk⟩)⟩

namespace Scalar

variable {n t : ℕ}

def SubsetSame (F : Family n) (t : ℕ) (f g : BooleanFunction n) : Prop :=
  ∀ U ∈ F, value (distinct U) t f = value (distinct U) t g

def subsetCount (n t : ℕ) := draws n * 2^(2*t)

theorem select_subsets (U : Pool n) (t : ℕ) :
    ∃ F : Family n, F.card ≤ subsetCount n t ∧ (∀ V ∈ F, V ⊆ U) ∧
      ∀ f g, SubsetSame F t f g → ∀ xs : Fin (2*t) → BitString n,
        (∀ i, xs i ∈ U) → moment f xs = moment g xs := by
  classical
  let D (fg : BooleanFunction n × BooleanFunction n) : Finset U.powerset :=
    univ.filter fun V => value (distinct V.val) t fg.1 ≠ value (distinct V.val) t fg.2
  have hI : Fintype.card (BooleanFunction n × BooleanFunction n) < 2^(draws n) := by
    simp only [draws,BooleanFunction,BitString,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_fin,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have : Nonempty U.powerset := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨p,hp⟩ := hits_dense D (by positivity : 0 < 2^(2*t)) hI
  let pick (i : Fin (draws n) × Fin (2^(2*t))) := (p i.1 i.2).val
  refine ⟨univ.image pick,card_image_le.trans (by simp [subsetCount]),?_,?_⟩
  · intro V hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_powerset.mp (p i.1 i.2).property
  intro f g he
  by_contra hn
  have hh : Fintype.card U.powerset ≤ 2^(2*t)*(D (f,g)).card := by
    rw [Fintype.card_coe,card_powerset]
    apply (distinguishes_many hn).trans
    apply Nat.mul_le_mul_left
    exact card_le_card_of_injOn (fun V => if h : V ∈ U.powerset then ⟨V,h⟩ else
      (⟨∅,mem_powerset.mpr (empty_subset _)⟩ : U.powerset))
      (fun V hv => by
        obtain ⟨hV,hg⟩ := mem_filter.mp hv
        simp [D,hV,hg])
      (fun V hv W hw hh => by
        have hV := (mem_filter.mp hv).1
        have hW := (mem_filter.mp hw).1
        simpa [hV,hW] using congrArg Subtype.val hh)
  obtain ⟨j,k,hjk⟩ := hp (f,g) hh
  exact (mem_filter.mp hjk).2 (he (pick (j,k)) (mem_image_of_mem _ (mem_univ _)))

end Scalar

end Positions

end QGCT.Masking
