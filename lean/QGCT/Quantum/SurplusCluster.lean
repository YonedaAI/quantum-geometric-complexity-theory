module

public import QGCT.Quantum.SurplusRebuild

/-!
# Concentrating pairs of arcs by averaging over vertex sets

Suppose a pin touches at most four vertices. A uniformly chosen
set of slightly less than half the vertices contains a given pin
with probability at least one seventeenth, even when the endpoints
coincide. Double counting gives a simultaneous subfamily.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

variable {m t : ℕ} {I : Type}

private lemma ratio (hm : 100*m ≤ 201*(t+1-4)) :
    m.choose 4 ≤ 17*t.choose 4 := by
  have hh := Nat.pow_le_pow_left hm 4
  rw [mul_pow,mul_pow] at hh
  have hd := Nat.pow_sub_le_descFactorial t 4
  have he := Nat.descFactorial_le_pow m 4
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hd he
  have ht : 201^4 ≤ 17*100^4 := by decide
  apply le_of_mul_le_mul_left _ (Nat.factorial_pos 4)
  linarith only [hd,he,hh,Nat.mul_le_mul_right ((t+1-4)^4) ht]

lemma average_with {d c : ℕ} (S : Finset I) (V : I → Finset (Fin m)) (h : ∀ p, (V p).card ≤ d)
    (hm : m.choose d ≤ c*t.choose d) (ht : d ≤ t) (ht' : t ≤ m) :
    ∃ A ⊆ S, S.card ≤ c*A.card ∧ ∃ B : Finset (Fin m), B.card = t ∧ ∀ p ∈ A, V p ⊆ B := by
  have hs : d ≤ (univ : Finset (Fin m)).card := by simp;omega
  choose W hw hsub wc using fun i => exists_subsuperset_card_eq (subset_univ (V i)) (h i) hs
  let D := (univ : Finset (Fin m)).powersetCard t
  let F := fun B => S.filter fun i => W i ⊆ B
  have hd : D.card = m.choose t := by simp [D]
  obtain ⟨B,hB,hb⟩ := exists_max_image D (fun B => (F B).card)
    (card_pos.mp (by rw [hd];exact Nat.choose_pos ht'))
  have hh : S.card*(m-d).choose (t-d) ≤ m.choose t * (F B).card := by
    calc
      _ = ∑ i ∈ S, (D.filter (W i ⊆ ·)).card := by
        have hc (i : I) := card_filter_powersetCard_subset _ _ t (hsub i)
          (by rw [wc];exact ht)
        simp [D,hc,wc]
      _ = ∑ T ∈ D, (F T).card := by
        have e : (∑ i ∈ S, ∑ T ∈ D, if W i ⊆ T then 1 else 0) =
            ∑ T ∈ D, ∑ i ∈ S, if W i ⊆ T then 1 else 0 := sum_comm
        simpa only [F,sum_boole,Nat.cast_id] using e
      _ ≤ _ := (sum_le_sum hb).trans_eq (by simp [hd])
  refine ⟨F B,filter_subset _ _,?_,B,(mem_powersetCard.mp hB).2,
    fun i hi => (hw i).trans (mem_filter.mp hi).2⟩
  have hr : m.choose t ≤ c*(m-d).choose (t-d) := by
    apply le_of_mul_le_mul_left _ (Nat.choose_pos ht)
    rw [Nat.mul_comm _ (m.choose t),Nat.choose_mul ht]
    exact (Nat.mul_le_mul_right _ hm).trans_eq (by ring)
  apply le_of_mul_le_mul_right _ (Nat.choose_pos (Nat.sub_le_sub_right ht' d))
  exact hh.trans ((Nat.mul_le_mul_right _ hr).trans_eq (by ring))

lemma average (S : Finset I) (V : I → Finset (Fin m)) (h : ∀ p, (V p).card ≤ 4)
    (hm : 100*m ≤ 201*(t+1-4)) (ht : 4 ≤ t) (ht' : t ≤ m) :
    ∃ A ⊆ S, S.card ≤ 17*A.card ∧ ∃ B : Finset (Fin m), B.card = t ∧ ∀ p ∈ A, V p ⊆ B :=
  average_with S V h (ratio hm) ht ht'

end QGCT.Quantum.Surplus
