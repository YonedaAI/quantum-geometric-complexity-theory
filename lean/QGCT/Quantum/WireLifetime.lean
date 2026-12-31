module

public import QGCT.Quantum.WireSchedule

/-!
# Cumulative storage of one-pass circuit schedules

Moving k input bits from Alice to Bob can reduce the number of bits
required to identify a communication row by at most k. Thus a large
indexing restriction at one time imposes a triangular lower bound on
the entire history of live values leading up to that time.

For directed Hamiltonian cycle, the resulting lower bound on the sum
of all wire lifetimes is quartic in the number of vertices, equivalently
quadratic in the number of input bits.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits
open QGCT.BooleanSemantics

namespace QGCT.Quantum

variable {σ : Signature} {n : ℕ} {C : Circuit σ n 1}

namespace DAGCut

private lemma nested_mix {D E : Finset (Fin n)} (h : E ⊆ D) {x x' : BitString n}
    (he : ∀ i ∈ D \ E, x i = x' i) (y : BitString n) :
    mix E x' (mix D x y) = mix D x' y := by
  funext i
  by_cases hi : i ∈ E
  · simp [mix, hi, h hi]
  · by_cases hj : i ∈ D
    · simp [mix, hi, hj, he _ (mem_sdiff.mpr ⟨hj, hi⟩)]
    · simp [mix, hi, hj]

/-- If a larger input block admits an indexing restriction, the omitted
bits together with the smaller cut's reply tables still encode its table. -/
theorem index_le_of_subset {D E : Finset (Fin n)} (K : DAGCut C E)
    {I : Interpretation σ Bool} {f : BooleanFunction n} (hc : C.Computes I (single f))
    (hED : E ⊆ D) {k : ℕ} (x : BitString k → BitString n) (y : Fin k → BitString n)
    (h : ∀ d i, f (mix D (x d) (y i)) = d i) :
    k ≤ K.tableBits + (D \ E).card := by
  let code (d : BitString k) : K.ReplyTables × (↥(D \ E) → Bool) :=
    (K.tables I (x d), fun i => x d i)
  have hi : Function.Injective code := by
    intro d d' hcode
    obtain ⟨ht, hu⟩ := Prod.mk.inj hcode
    have hx (i) (hi : i ∈ D \ E) : x d i = x d' i := congrFun hu ⟨i, hi⟩
    funext i
    have he := K.eval_eq_of_reply_eq I (K.reply_eq_of_tables_eq I ht) (mix D (x d) (y i))
    rw [nested_mix hED (fun _ _ => rfl), nested_mix hED hx, hc, hc, single_apply,
      single_apply, h, h] at he
    exact he
  have hcard := Fintype.card_le_of_injective code hi
  rw [Fintype.card_prod, K.card_replyTables] at hcard
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa only [BitString, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Fintype.card_bool, pow_add] using hcard

end DAGCut

namespace WireSchedule

/-- Number of time cuts at which a given wire is live. -/
def lifetime (T : WireSchedule C) (w : Wire n C.size) : ℕ :=
  ((range (T.lastTime + 2)).filter fun t => w ∈ T.live t).card

/-- Total storage, charging one bit per live wire per time step. -/
def cumulative (T : WireSchedule C) : ℕ := ∑ t ∈ range (T.lastTime + 2), (T.live t).card

theorem sum_lifetime (T : WireSchedule C) : (∑ w, T.lifetime w) = T.cumulative := by
  simp only [lifetime, card_filter, cumulative]
  rw [sum_comm]
  simp

/-- At most one input appears per tick. -/
theorem new_inputs_le (T : WireSchedule C) (s t : ℕ) :
    (T.inputsBefore t \ T.inputsBefore s).card ≤ t - s := by
  rw [← Nat.card_Ico]
  apply card_le_card_of_injOn (fun i => T.time (.input i)) _ T.inputs_injective.injOn
  intro i hi
  obtain ⟨ht, hs⟩ := mem_sdiff.mp hi
  exact mem_Ico.mpr ⟨le_of_not_gt (mt (T.mem_inputsBefore s i).mpr hs),
    (T.mem_inputsBefore t i).mp ht⟩

/-- A local bound at every earlier time, with no loss for intervening gates. -/
theorem live_before_index (T : WireSchedule C) {I : Interpretation σ Bool} {f : BooleanFunction n}
    (hc : C.Computes I (single f)) {s t k : ℕ} (hst : s ≤ t)
    (x : BitString k → BitString n) (y : Fin k → BitString n)
    (h : ∀ d i, f (mix (T.inputsBefore t) (x d) (y i)) = d i) :
    k ≤ (T.live s).card + (t - s) := by
  have hsub : T.inputsBefore s ⊆ T.inputsBefore t := by
    intro i hi
    exact (T.mem_inputsBefore t i).mpr (((T.mem_inputsBefore s i).mp hi).trans_le hst)
  have htab := (T.cut s).tableBits_le_bandwidth
  rw [T.no_feedback, card_empty, pow_zero, mul_one, ← T.live_eq_ports] at htab
  exact ((T.cut s).index_le_of_subset hc hsub x y h).trans
    (Nat.add_le_add htab (T.new_inputs_le s t))

/-- A k-bit indexing table forces at least k(k+1)/2 units of cumulative
storage, independent of how the rest of the circuit is scheduled. -/
theorem cumulative_of_index (T : WireSchedule C) {I : Interpretation σ Bool} {f : BooleanFunction n}
    (hc : C.Computes I (single f)) {t k : ℕ} (ht : t ≤ T.lastTime + 1)
    (x : BitString k → BitString n) (y : Fin k → BitString n)
    (h : ∀ d i, f (mix (T.inputsBefore t) (x d) (y i)) = d i) :
    (k + 1) * k ≤ T.cumulative * 2 := by
  have hkt : k ≤ t := by
    simpa [live] using T.live_before_index hc (Nat.zero_le _) x y h
  have hsum : (∑ u ∈ range (k + 1), u) ≤ T.cumulative := by
    apply sum_le_sum_of_injOn (fun u => t - k + u)
    · exact (fun _ _ _ _ h => Nat.add_left_cancel h)
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
      rw [mem_range] at hu ⊢
      omega
    · intro u hu
      rw [mem_range] at hu
      have hcut := T.live_before_index hc (show t - k + u ≤ t by omega) x y h
      omega
    · exact fun _ _ _ => Nat.zero_le _
  simpa only [sum_range_id_mul_two, Nat.add_sub_cancel] using Nat.mul_le_mul_right 2 hsum

/-- The storage used across the entire schedule is at least m⁴/5120000.
No upper bound on the gate count, gate arity, or fanout is required. -/
theorem hamiltonian_cumulative {m : ℕ} {C : Circuit σ (m * m) 1}
    (T : WireSchedule C) {I : Interpretation σ Bool}
    (hc : C.Computes I (single (directedHamiltonian m))) (hm : 32 ≤ m) :
    m ^ 4 ≤ 5120000 * ∑ w, T.lifetime w := by
  obtain ⟨t, ht, hb⟩ := T.exists_balanced_time
  obtain ⟨k, hk, x, y, h⟩ := ArcCut.balanced_index hb hm
  have hs := T.cumulative_of_index hc ht x y h
  rw [sum_lifetime]
  nlinarith [Nat.mul_le_mul hk hk]

end WireSchedule

end QGCT.Quantum
