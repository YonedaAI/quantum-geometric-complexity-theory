module

public import QGCT.Quantum.SatFlowPrices

/-!
# A single set of input positions with a uniform local entropy bound
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open QGCT.Quantum.Unbranched

variable {R P : Finset (Pins C)} {v w : Pins C}

open Function

variable {π : Fin k ↪ Fin n} {j : Fin n}

lemma read_subset (hp : Projection e) (C : Circuit signature L 1)
    (π : Fin k ↪ Fin n) (x : BitString n) :
    reads C (e ∘ restrictTo π x) ≤ ∑ j, price C e (π j) := by
  unfold price reads
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (j : Fin k) (i : Fin L) =>
    if ∀ u, e u i = u (π j) then uses C (.input i) else 0)]
  refine sum_le_sum fun i _ => ?_
  unfold inputCost
  split
  · simp
  rename_i hn
  rcases hp i with ⟨c,hc⟩|⟨j,hj⟩
  · exact (hn ⟨c,fun _ => hc _⟩).elim
  have he : ∃ r, π r = j := by
    by_contra hr
    exact hn ⟨x j,fun u => (hj _).trans (restrict_out hr x u)⟩
  obtain ⟨r,rfl⟩ := he
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ r))
  rw [ite_eq_left hj,Nat.mul_one]

def localEntropy (C : Circuit signature L 1) (e : BitString n → BitString L)
    (π : Fin k ↪ Fin n) (x : BitString n) :=
  shellEntropy (record C (e ∘ restrictTo π x) (roots C))

lemma local_nonneg (C : Circuit signature L 1) (e : BitString n → BitString L)
    (π : Fin k ↪ Fin n) (x : BitString n) : 0 ≤ localEntropy C e π x := shell_nonneg _

/-- Every choice of free input positions and every assignment of all
other positions obey this bound on the two central layers. -/
theorem local_lower (hp : Projection e) (hf : Alternates (response C e))
    (π : Fin k ↪ Fin n) (x : BitString n) :
    (k:ℝ)^2 ≤ 4 * ((∑ i, price C e (π i) : ℕ):ℝ) * localEntropy C e π x :=
  (shell_lower (C:=C) (hp.restrictTo π x) (hf.restrictTo π x)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (read_subset hp C π x)) (by norm_num)) (local_nonneg _ _ _ _))

def cheap (C : Circuit signature L 1) (e : BitString n → BitString L) (m : ℕ) :=
  univ.filter fun i => price C e i ≤ m

lemma cheap_many (C : Circuit signature L 1) (e : BitString n → BitString L)
    (m : ℕ) (h : 2*(2*C.size+1) ≤ n*m) : n ≤ 2*(cheap C e m).card := by
  let A := univ.filter fun i => ¬ price C e i ≤ m
  have ht : (cheap C e m).card + A.card = n := by
    unfold cheap A
    rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  have hu : A.card*m ≤ 2*C.size+1 := by
    have hi : (∑ _ ∈ A, m) ≤ ∑ j ∈ A, price C e j :=
      sum_le_sum fun j hj => (lt_of_not_ge (mem_filter.mp hj).2).le
    rw [sum_const,smul_eq_mul] at hi
    exact hi.trans ((sum_le_sum_of_subset (subset_univ _)).trans
      ((price_total _ _).trans (reads_bound _ _)))
  have hm : 0 < m := by by_contra! e;rw [show m = 0 by omega,Nat.mul_zero] at h;omega
  have hi := Nat.le_of_mul_le_mul_right (show 2*A.card*m ≤ n*m by rw [Nat.mul_assoc];omega) hm
  omega

theorem every_restriction (hp : Projection e) (hf : Alternates (response C e))
    (hs : ∀ i, π i ∈ cheap C e m) (x : BitString n) :
    (k:ℝ) ≤ 4 * m * localEntropy C e π x := by
  have hl := local_lower hp hf π x
  have hu : (∑ i, price C e (π i)) ≤ k*m := by
    have ht := sum_le_sum (s:=univ) fun i _ => (mem_filter.mp (hs i)).2
    simpa [smul_eq_mul] using ht
  have he := hl.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by norm_num)) (local_nonneg _ _ _ _))
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    rw [Nat.cast_zero]
    exact mul_nonneg (by positivity) (local_nonneg _ _ _ _)
  rw [Nat.cast_mul,sq] at he
  exact le_of_mul_le_mul_left (he.trans_eq (by ring))
    (by exact_mod_cast h : (0:ℝ) < k)

end QGCT.Quantum.SatFlow
