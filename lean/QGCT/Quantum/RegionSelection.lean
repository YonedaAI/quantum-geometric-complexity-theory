module

public import QGCT.Quantum.AllGuests
public import QGCT.Quantum.ColoredPacking

/-!
# Counting invitations by conflict degree

A class with no neighbors accepts an active vertex whenever its arc
rises. A class with one neighbor accepts it on at least one sixth of
orders. Summing these estimates charges just one unit to each vertex
of degree three and nothing to vertices of smaller degree.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.ArcOrders QGCT.Quantum.Backbone

namespace QGCT.Quantum.Triples.Layout

variable {m : ℕ} {C : Circuit signature (m*m) 1}
    {D : Finset (Fin (m*m))} {A : Layout C D} (B : A.Palette)

private lemma invite_count (hd : D ⊆ arcInputs m) (i : ↥D) (a : Fin 3) :
    2*Fintype.card (Orders m) ≤
      (if B.color i = a then 2*Fintype.card (Orders m) else 0) +
      ((A.neighbors i).filter fun j => B.color j = a).card * Fintype.card (Orders m) +
      6*frequency (fun ρ => i ∈ B.invited (risingSet D ρ) a) := by
  by_cases ha : B.color i = a
  · rw [ite_eq_left ha]; omega
  rw [ite_eq_right ha,zero_add]
  let N := (A.neighbors i).filter fun j => B.color j = a
  by_cases h : N.Nonempty
  · by_cases hs : N.card ≤ 1
    swap
    · exact (Nat.mul_le_mul_right _ (show 2 ≤ N.card by omega)).trans (Nat.le_add_right _ _)
    have he : N.card = 1 := Nat.le_antisymm hs (card_pos.mpr h)
    obtain ⟨j,hj⟩ := h
    have hne : i.val ≠ j.val :=
      fun he => (A.mem_neighbors.mp (mem_filter.mp hj).1).1 (Subtype.ext he.symm)
    rw [show ((A.neighbors i).filter fun j => B.color j = a).card = 1 from he,
      one_mul,two_mul]
    apply Nat.add_le_add_left
    apply (rising_separate (hd i.property) (hd j.property) hne).trans
    apply Nat.mul_le_mul_left _ (ArcOrders.monotone ?_)
    intro ρ hρ
    refine (B.mem_invited _ _ _).mpr ⟨(mem_risingSet _ _).mpr hρ.1,ha,fun x hx he => ?_⟩
    have hxe : x = j := card_le_one.mp hs _ (mem_filter.mpr ⟨hx,he⟩) _ hj
    subst x
    exact fun hh => hρ.2 ((mem_risingSet _ _).mp hh)
  have hle := (rising_half (hd i.property)).trans (Nat.mul_le_mul_left 2
    (ArcOrders.monotone (G := fun ρ => i ∈ B.invited (risingSet D ρ) a) fun _ hρ =>
      (B.mem_invited _ _ _).mpr ⟨(mem_risingSet _ _).mpr hρ,ha,
        fun x hx he _ => h ⟨x,mem_filter.mpr ⟨hx,he⟩⟩⟩))
  omega

private lemma invite_total (hd : D ⊆ arcInputs m) (i : ↥D) :
    8*Fintype.card (Orders m) ≤
      (if i ∈ A.crowded then Fintype.card (Orders m) else 0) +
      6*(2*frequency (fun ρ => i ∈ risingSet D ρ) +
        ∑ a, frequency fun ρ => i ∈ B.invited (risingSet D ρ) a) := by
  have h := sum_le_sum (s := univ) (fun a _ => invite_count B hd i a)
  have hpart : ∑ a, ((A.neighbors i).filter fun j => B.color j = a).card =
      (A.neighbors i).card := by
    simpa using sum_fiberwise (A.neighbors i) B.color (fun _ => 1 : ↥D → ℕ)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib,
    sum_add_distrib,← sum_mul,hpart,← mul_sum] at h
  simp only [sum_ite_eq,mem_univ,ite_true] at h
  have hs := (rising_half (hd i.property)).trans (Nat.mul_le_mul_left 2
    (ArcOrders.monotone (G := fun ρ => i ∈ risingSet D ρ)
      fun _ hρ => (mem_risingSet _ _).mpr hρ))
  split
  · have he := Nat.mul_le_mul_right (Fintype.card (Orders m)) (A.degree i)
    omega
  · rename_i h'
    have hd' : (A.neighbors i).card ≤ 2 :=
      le_of_not_gt (fun h => h' (mem_filter.mpr ⟨mem_univ _,h⟩))
    have he := Nat.mul_le_mul_right (Fintype.card (Orders m)) hd'
    omega

theorem region_selection (hd : D ⊆ arcInputs m) :
    ∃ ρ, ∃ T ⊆ risingSet D ρ, 8*D.card ≤ 36*T.card + A.crowded.card ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (A.pick i).set (A.pick j).set := by
  obtain ⟨B⟩ := A.palette
  have hi := sum_le_sum (s := univ) (fun i _ => invite_total B hd i)
  rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul,sum_add_distrib,
    ← sum_filter,sum_const,smul_eq_mul,← mul_sum,sum_add_distrib,← mul_sum,
    frequency_sum] at hi
  have hc : (univ.filter fun i : ↥D => i ∈ A.crowded) = A.crowded := by ext; simp
  have he : (∑ i : ↥D, ∑ a, frequency fun ρ => i ∈ B.invited (risingSet D ρ) a) =
      ∑ ρ, ∑ a, (B.invited (risingSet D ρ) a).card := by
    rw [sum_comm, sum_comm (s := (univ : Finset (Orders m)))]
    exact sum_congr rfl (fun a _ => frequency_sum (fun ρ => B.invited (risingSet D ρ) a))
  rw [hc,he,mul_sum,← sum_add_distrib] at hi
  let w := fun ρ => B.score (risingSet D ρ)
  obtain ⟨ρ,_,hρ⟩ := exists_max_image univ w univ_nonempty
  have hmax := sum_le_sum hρ
  rw [sum_const,card_univ,smul_eq_mul] at hmax
  have hw : 8*D.card ≤ 6*w ρ + A.crowded.card := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Orders m))
    linarith only [hi.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 6 hmax) _)]
  obtain ⟨T,hT,hsize,hdis⟩ := B.full_selection (risingSet D ρ)
  change w ρ ≤ 6*T.card at hsize
  exact ⟨ρ,T,hT,by omega,hdis⟩

end QGCT.Quantum.Triples.Layout
