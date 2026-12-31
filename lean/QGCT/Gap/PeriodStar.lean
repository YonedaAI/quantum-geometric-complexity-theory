module

public import QGCT.Gap.PeriodCopies

/-!
# Sharp price range at fixed output cardinality

Every nonempty family of m triples has price in [m+1,2m].
A single common pair gives the lower endpoint exactly.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

namespace Copies

variable {k d : ℕ}

theorem pay_floor (hf : F.Nonempty) (N : ℕ) :
    N*(F.card+1) ≤ payment (outputs F) N := by
  obtain ⟨t,ht⟩ := hf
  let i : F := ⟨t,ht⟩
  let v (j : F) := if j = i then N else 0
  have hv : Incidence.Fits (edges F) N v := by
    intro D
    have hs : ∑ j, v j = N := by simp [v]
    exact (sum_le_sum fun j _ => show (if D ∈ edges F j then v j else 0) ≤ v j
      by split <;> omega).trans_eq hs
  have hs := price_bound hv
  simpa [v,Nat.mul_succ] using hs

theorem pay_ceiling (F : Family n) (N : ℕ) :
    payment (outputs F) N ≤ N*(2*F.card) := by
  obtain ⟨v,hv,he⟩ := optimum_pack F N
  have h (i : F) : v i ≤ N := by
    obtain ⟨D,hD⟩ := Block.hit_some i.val
    have ht := single_le_sum (s:=univ) (f:=fun j : F => if D ∈ edges F j then v j else 0)
      (fun j _ => Nat.zero_le _) (mem_univ i)
    rw [ite_eq_left (show D ∈ edges F i by simpa [edges] using hD)] at ht
    exact ht.trans (hv D)
  have hs : (∑ i, v i) ≤ ∑ _ : F, N := sum_le_sum fun i _ => h i
  rw [he]
  refine le_trans (Nat.add_le_add_left hs _) (le_of_eq ?_)
  simp
  ring

theorem price_range (hf : F.Nonempty) (hp : maximumPrice (outputs F) = d) :
    F.card + 1 ≤ d ∧ d ≤ 2*F.card := by
  obtain ⟨N,hN,_,_,hb⟩ := common F
  have he := (payment_exact _ _).mp hb
  rw [hp,← Nat.cast_mul,Nat.cast_inj] at he
  exact ⟨Nat.le_of_mul_le_mul_left ((pay_floor hf N).trans_eq he) hN,
    Nat.le_of_mul_le_mul_left (he.symm.trans_le (pay_ceiling _ N)) hN⟩

theorem star (hk : 0 < k) :
    ∃ F : Family (k+2), F.card = k ∧
      ∀ N, batchCost (outputs F) N = N*(k+1) ∧ payment (outputs F) N = N*(k+1) := by
  let D : Pair (k+2) := ⟨{0,1},by simp⟩
  let I := D.valᶜ
  have hi : I.card = k := by simp [I,card_compl,D.property]
  let t (i : I) : Triple (k+2) :=
    ⟨insert i.val D.val,by rw [card_insert_of_notMem (mem_compl.mp i.property),D.property]⟩
  have ht : Function.Injective t := by
    intro i j he
    have h : i.val ∈ (t j).val := he ▸ (show i.val ∈ (t i).val from mem_insert_self _ _)
    exact Subtype.ext ((mem_insert.mp h).resolve_right (mem_compl.mp i.property))
  let F : Family (k+2) := univ.image t
  have hc : F.card = k := by simp [F,card_image_of_injective _ ht,hi]
  have hh (i : F) : D ∈ edges F i := by
    obtain ⟨j,_,hj⟩ := mem_image.mp i.property
    rw [edges,← hj,mem_eligible]
    exact subset_insert _ _
  refine ⟨F,hc,fun N => ?_⟩
  let u (E : Pair (k+2)) := if E = D then N else 0
  have hu : Incidence.Demand (edges F) N u := by intro i; simp [u,hh]
  have hb := cover_bound hu
  have hp := pay_floor (card_pos.mp (hc.symm ▸ hk : 0 < F.card)) N
  have he : ∑ j, u j = N := by simp [u]
  rw [he,hc,← Nat.mul_succ] at hb
  rw [hc] at hp
  have h := payment_le (outputs F) N
  exact ⟨le_antisymm hb (hp.trans h),le_antisymm (h.trans hb) hp⟩

end Copies

end QGCT.Gap.Cover.Determinants
