module

public import QGCT.Gap.CubeCover

/-!
# A four-cube submodular price at gate budget 90

W counts the weighted covered edges. There is a fixed charge of
18 as soon as W becomes positive. The remaining price is 3W on
self-dual pools and 2W+72 otherwise. This is two copies of the
edge coverage plus one copy where breaking self-duality covers
every edge at once.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.FourCube

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {S T : Pool n} {f : BooleanFunction n}

namespace Diagram

variable (Dg : Diagram n)

def amount (S : Pool n) :=
  (if Dg.score S = 0 then 0 else 18) + 2*Dg.score S + if DualPool S then Dg.score S else 72

theorem amount_mono : Monotone Dg.amount := by
  intro S T h
  have hm := Dg.score_mono h
  have hh : DualPool T → DualPool S := fun ht => ht.subset h
  have hl := Dg.score_le S
  unfold amount
  split_ifs <;> first | omega | tauto

theorem amount_square (S T : Pool n) :
    Dg.amount (S ∪ T) + Dg.amount (S ∩ T) ≤ Dg.amount S + Dg.amount T := by
  have hh := Dg.square S T
  have hs := Dg.score_mono (Set.inter_subset_left (s := S) (t := T))
  have ht := Dg.score_mono (Set.inter_subset_right (s := S) (t := T))
  have h₀ : (if Dg.score (S ∪ T) = 0 then 0 else 18) + (if Dg.score (S ∩ T) = 0 then 0 else 18) ≤
      (if Dg.score S = 0 then 0 else 18) + (if Dg.score T = 0 then 0 else 18) := by
    split_ifs <;> omega
  unfold amount
  rw [add_add_add_comm,add_add_add_comm _ (if DualPool S then _ else _)]
  apply Nat.add_le_add
  · omega
  have hu : DualPool S → DualPool T → DualPool (S ∪ T) :=
    fun ha hb f hf => hf.elim (ha f) (hb f)
  have hl : DualPool S → DualPool (S ∩ T) := fun h => h.subset Set.inter_subset_left
  have hr : DualPool T → DualPool (S ∩ T) := fun h => h.subset Set.inter_subset_right
  have hu' := Dg.score_le (S ∪ T)
  have hi := Dg.score_le (S ∩ T)
  split_ifs <;> first | omega | tauto

theorem amount_not (hf : f ∈ S) : Dg.amount (insert (fun x => !(f x)) S) ≤ Dg.amount S + 90 := by
  have hh := Dg.scores_neg hf
  by_cases hs : DualPool S
  · have ht : DualPool (insert (fun x => !(f x)) S) := by
      rintro _ (rfl | hg)
      · exact (hs f hf).neg
      exact hs _ hg
    have hu := weight_dual (Dg.read_dual (hs f hf))
    have hl := Dg.scores_drop hf
    simp only [amount,ht,hs,ite_true]
    split_ifs <;> omega
  have ht : ¬ DualPool (insert (fun x => !(f x)) S) :=
    fun h => hs (h.subset (Set.subset_insert _ _))
  have hu := weight_bound (Dg.read f)
  simp only [amount,ht,hs,ite_false]
  split_ifs <;> omega

theorem amount_step (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ S) : Dg.amount (insert (applyGate o v) S) ≤ Dg.amount S+90 := by
  by_cases ho : o = .not
  · subst o
    exact Dg.amount_not (hv 0)
  have hh := Dg.scores_other S o ho v hv
  have hu := Dg.score_le S
  unfold amount
  split_ifs <;> omega

def price : SubmodPrice n 90 where
  value := Dg.amount
  mono := Dg.amount_mono
  free := by simp [amount,Dg.score_inputs,dual_inputs]
  submod := Dg.amount_square
  step := Dg.amount_step

theorem price_invariant : ProfileInvariant 2 Dg.price.value := by
  intro S T h
  have hh : DualPool S ↔ DualPool T := by
    have he := asymmetry_invariant n S T h
    unfold asymmetry at he
    split_ifs at he <;> simp_all
  change Dg.amount S = Dg.amount T
  simp only [amount,hh,Dg.score_invariant S T h]

theorem price_full (hs : ∀ e, ¬ Dg.flat S e) : Dg.price.value S = 234 := by
  have he : Dg.hit S = fun _ => 1 := funext fun e => ite_eq_right (hs e)
  change Dg.amount S = _
  simp [amount,score,he]

theorem rate_full (hs : ∀ e, ¬ Dg.flat S e) : 13/5 ≤ invariantRate 2 S := by
  have hh := Dg.price_invariant.rate_le (by decide) S
  rw [Dg.price_full hs] at hh
  norm_num at hh
  exact hh

end Diagram

end QGCT.Gap.Slices.FourCube
