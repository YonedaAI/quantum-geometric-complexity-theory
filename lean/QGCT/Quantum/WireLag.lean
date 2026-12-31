module

public import QGCT.Quantum.WireLifetime
public import Cslib.Computability.Circuit.Boolean.Basic

/-!
# Size and the time between a value's production and its use

Each gate argument contributes the gap between the time its source wire
appears and the time of the consuming gate. The sum counts actual argument
edges, with no cost for retaining the output. We bound it below for every
one-pass schedule. Bounding each edge length consequently gives a size
tradeoff for bounded-fan-in Boolean DAGs.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits
open Cslib.ForMathlib.Equiv.Perm (matrixBits matrixBits_finProdFinEquiv)
open QGCT.BooleanSemantics

namespace QGCT.Quantum.WireSchedule

variable {σ : Signature} {n : ℕ} {C : Circuit σ n 1}

/-- Time between the production of an argument and its use. -/
def lag (T : WireSchedule C) (p : C.Slot) : ℕ :=
  T.time (.gate p.1) - T.time (C.slotWire p)

/-- Gate arguments that have already been produced but have yet to be used. -/
def pending (T : WireSchedule C) (t : ℕ) : Finset C.Slot :=
  univ.filter fun p => T.time (C.slotWire p) < t ∧ t ≤ T.time (.gate p.1)

lemma live_le_pending (T : WireSchedule C) {t : ℕ} (ht : t ≤ T.time (C.outputs 0)) :
    (T.live t).card ≤ (T.pending t).card := by
  apply le_trans _ (card_image_le (f := C.slotWire))
  apply card_le_card
  intro w hw
  obtain ⟨h, h'⟩ := (mem_filter.mp hw).2
  rcases h' with he | ⟨k, hk, j, rfl⟩
  · exact ((not_lt.mpr ht) (he ▸ h)).elim
  · exact mem_image.mpr ⟨⟨k, j⟩, mem_filter.mpr ⟨mem_univ _, h, hk⟩, rfl⟩

theorem sum_pending (T : WireSchedule C) :
    (∑ t ∈ range (T.lastTime + 2), (T.pending t).card) = ∑ p, T.lag p := by
  simp only [pending, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← card_filter]
  have he : ((range (T.lastTime + 2)).filter fun t =>
      T.time (C.slotWire p) < t ∧ t ≤ T.time (.gate p.1)) =
      Ioc (T.time (C.slotWire p)) (T.time (.gate p.1)) := by
    have hl : T.time (.gate p.1) ≤ T.lastTime := le_sup (f := T.time) (mem_univ _)
    ext t
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  rw [he, Nat.card_Ioc]
  rfl

/-- Before the output appears, all storage can be charged directly to
actual gate argument edges. -/
theorem lag_of_index (T : WireSchedule C) {I : Interpretation σ Bool} {f : BooleanFunction n}
    (hc : C.Computes I (single f)) {t k : ℕ} (ht : t ≤ T.time (C.outputs 0))
    (x : BitString k → BitString n) (y : Fin k → BitString n)
    (h : ∀ d i, f (mix (T.inputsBefore t) (x d) (y i)) = d i) :
    (k + 1) * k ≤ (∑ p, T.lag p) * 2 := by
  have hkt : k ≤ t := by
    simpa [live] using T.live_before_index hc (Nat.zero_le _) x y h
  have hsum : (∑ u ∈ range (k + 1), u) ≤ ∑ p, T.lag p := by
    rw [← sum_pending]
    apply sum_le_sum_of_injOn (fun u => t - k + u)
    · exact (fun _ _ _ _ h => Nat.add_left_cancel h)
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
      rw [mem_range] at hu ⊢
      have hl : T.time (C.outputs 0) ≤ T.lastTime := le_sup (f := T.time) (mem_univ _)
      omega
    · intro u hu
      rw [mem_range] at hu
      have hcut := T.live_before_index hc (show t - k + u ≤ t by omega) x y h
      exact (show u ≤ (T.live (t - k + u)).card by omega).trans (T.live_le_pending (by omega))
    · exact fun _ _ _ => Nat.zero_le _
  simpa only [sum_range_id_mul_two, Nat.add_sub_cancel] using Nat.mul_le_mul_right 2 hsum

/-- Once the output is produced, only inputs already seen can affect it. -/
theorem output_determined (T : WireSchedule C) {I : Interpretation σ Bool} {f : BooleanFunction n}
    (hc : C.Computes I (single f)) {t : ℕ} (ht : T.time (C.outputs 0) < t)
    {x y : BitString n} (hxy : ∀ i ∈ T.inputsBefore t, x i = y i) : f x = f y := by
  let K := T.cut t
  have he : K.sent I (!true) x = K.sent I (!true) y := by
    funext w
    have hw : w.val ∈ (T.cut t).ports false := w.property
    rw [T.no_feedback] at hw
    exact (notMem_empty _ hw).elim
  have ho : K.owner (C.outputs 0) = true := by rw [cut_owner]; exact decide_eq_true ht
  have hx := K.localValue_sent I x x _ _ ho (fun _ _ => rfl)
  have hy := K.localValue_sent I y x _ _ ho (fun i hi => hxy i (by simpa [DAGCut.owner] using hi))
  rw [he] at hx
  have hout : C.eval I x 0 = C.eval I y 0 := hx.symm.trans hy
  rw [hc, hc, single_apply, single_apply] at hout
  exact hout

section Graph

variable {m : ℕ} {C : Circuit σ (m * m) 1} {I : Interpretation σ Bool}

/-- Every off-diagonal arc must have been read before a Hamiltonian output
can be determined. A cycle containing that arc witnesses the dependence. -/
theorem hamiltonian_input_time (T : WireSchedule C)
    (hc : C.Computes I (single (directedHamiltonian m))) {i j : Fin m} (hne : i ≠ j) :
    T.time (.input (finProdFinEquiv (i, j))) ≤ T.time (C.outputs 0) := by
  obtain ⟨π, hπ, he⟩ := exists_cycle_image {i} {j} (by simp) (by simpa using hne.symm)
  have hij : π i = j := by simpa using he
  let x := matrixBits π
  let y : BitString (m * m) := Function.update x (finProdFinEquiv (i, j)) false
  have hx : directedHamiltonian m x = true := directedHamiltonian_iff.mpr
    ⟨π, hπ, fun k => by simp [x, matrixBits_finProdFinEquiv]⟩
  by_contra! h
  have hxy : directedHamiltonian m x = directedHamiltonian m y := by
    apply T.output_determined hc (Nat.lt_succ_self _)
    intro k hk
    rw [mem_inputsBefore] at hk
    have hne' : k ≠ finProdFinEquiv (i, j) := by rintro rfl; omega
    exact (Function.update_of_ne hne' _ _).symm
  obtain ⟨ρ, _, hρ⟩ := directedHamiltonian_iff.mp (hxy.symm.trans hx)
  have hi := hρ i
  by_cases he' : ρ i = j
  · simp [y, he'] at hi
  · have hne' : finProdFinEquiv (i, ρ i) ≠ finProdFinEquiv (i, j) :=
      finProdFinEquiv.injective.ne (fun h => he' (congrArg Prod.snd h))
    simp [y, Function.update_of_ne hne', x, matrixBits_finProdFinEquiv, hij, Ne.symm he'] at hi

/-- The sum is over actual gate argument slots. In particular, the
time spent retaining the designated output does not enter the bound. -/
theorem hamiltonian_total_lag (T : WireSchedule C)
    (hc : C.Computes I (single (directedHamiltonian m))) (hm : 32 ≤ m) :
    m ^ 4 ≤ 5120000 * ∑ p, T.lag p := by
  obtain ⟨t, ht, hb⟩ := T.exists_balanced_time
  obtain ⟨k, hk, x, y, h⟩ := ArcCut.balanced_index hb hm
  have hpos : 0 < (activeArcs (T.inputsBefore t)ᶜ).card := by
    have hsum := ArcCut.active_sum (T.inputsBefore t)
    have hp : 0 < m * (m - 1) := Nat.mul_pos (by omega) (by omega)
    unfold QGCT.BooleanSemantics.Balanced at hb
    omega
  obtain ⟨⟨i, j⟩, he⟩ := card_pos.mp hpos
  obtain ⟨hne, hu⟩ := mem_activeArcs.mp he
  rw [mem_compl, mem_inputsBefore] at hu
  have htime := (le_of_not_gt hu).trans (T.hamiltonian_input_time hc hne)
  have hs := T.lag_of_index hc htime x y h
  nlinarith [Nat.mul_le_mul hk hk]

/-- Size times maximum argument lag controls the total length of
dependencies for any signature of bounded fan-in. -/
theorem hamiltonian_size_lag (T : WireSchedule C)
    (hc : C.Computes I (single (directedHamiltonian m))) (hm : 32 ≤ m) {r L : ℕ}
    (hr : C.FanInAtMost r) (hL : ∀ p, T.lag p ≤ L) :
    m ^ 4 ≤ 5120000 * r * C.size * L := by
  have hslots : Fintype.card C.Slot ≤ r * C.size := by
    simpa only [Circuit.Slot, Fintype.card_sigma, Fintype.card_fin, C.sum_outDeg] using
      C.sum_outDeg_le_of_fanInAtMost hr
  have he : (∑ p, T.lag p) ≤ Fintype.card C.Slot * L := by
    simpa using sum_le_card_nsmul univ T.lag L (fun p _ => hL p)
  apply (T.hamiltonian_total_lag hc hm).trans
  simpa only [mul_assoc] using Nat.mul_le_mul_left 5120000 (he.trans (Nat.mul_le_mul_right _ hslots))

/-- Specialization to the standard De Morgan basis. -/
theorem deMorgan_size_lag {C : Circuit Boolean.signature (m * m) 1} (T : WireSchedule C)
    (hc : C.Computes Boolean.interpretation (single (directedHamiltonian m)))
    (hm : 32 ≤ m) {L : ℕ} (hL : ∀ p, T.lag p ≤ L) :
    m ^ 4 ≤ 10240000 * C.size * L :=
  T.hamiltonian_size_lag hc hm C.fanInAtMost_two hL

end Graph

end QGCT.Quantum.WireSchedule
