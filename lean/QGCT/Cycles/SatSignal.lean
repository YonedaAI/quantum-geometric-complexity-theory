module

public import QGCT.Cycles.SatFree

/-!
# The exact arithmetic support and size of the SAT comparison signal

Every missing free coordinate annihilates the difference. Every parity
probe containing the output and all free coordinates has the same absolute
first-coefficient difference, with its sign determined by the fixed bits.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

open QGCT.Langlands.Arithmetic

def polarity (x : BitString n) := fun i => !(x i)

theorem phase_parity (x : BitString n) : phaseSign (parityBit (List.ofFn x)) = walsh x univ := by
  induction n with
  | zero => simp [phaseSign,parityBit,walsh]
  | succ n ih =>
    rw [List.ofFn_succ,parity_cons,phaseSign_xor,ih,walsh,walsh,Fin.prod_univ_succ]

theorem flip_phase (b : Bool) : phaseSign (!b) = -phaseSign b := by
  cases b <;> norm_num [phaseSign]

theorem polarity_walsh (x : BitString n) (S : Finset (Fin n)) :
    walsh (polarity x) S = (-1:ℂ)^S.card * walsh x S := by
  simp only [walsh, polarity, flip_phase, Finset.prod_neg]

theorem complementary (x : BitString n) (S : Finset (Fin n)) :
    phaseSign (parityBit (List.ofFn x)) * walsh (polarity x) S =
      (-1:ℂ)^S.card * walsh x (univ \ S) := by
  have hi : walsh x (univ \ S) * walsh x S = walsh x univ := prod_sdiff (subset_univ _)
  rw [phase_parity, polarity_walsh, ← hi]
  calc
    _ = (-1:ℂ)^S.card * walsh x (univ \ S) * walsh x S ^ 2 := by ring
    _ = _ := by rw [walsh_sq,mul_one]

def fixedMask (n : ℕ) : BitString n := fun i => decide (i.val ≠ 2 ∧ i.val ≠ 4)

def direction (S : Finset (Fin n)) := (-1:ℂ)^S.card * walsh (fixedMask n) (univ \ S)

theorem fixed_sign (hn : 5 ≤ n) (x : BitString n) (hx : inside x)
    {S : Finset (Fin n)} (hs : exposed n ⊆ S) :
    phaseSign (parityBit (List.ofFn x)) * walsh (polarity x) S = direction S := by
  rw [complementary,direction]
  congr 1
  unfold walsh
  apply Finset.prod_congr rfl
  intro j hj
  have hh : j ∉ exposed n := fun h => (mem_sdiff.mp hj).2 (hs h)
  exact congrArg phaseSign (fixed_coordinate hn x hx j hh)

theorem direction_unit (S : Finset (Fin n)) : ‖direction S‖ = 1 := by
  rcases sq_eq_one_iff.mp (walsh_sq (fixedMask n) (univ \ S)) with h|h <;>
    simp [direction,h]

theorem walsh_readout (f : Predicate n r) (x : BitString n) (w : BitString r)
    (S : Finset (Fin n)) :
    walsh (readout f (x,w)) (insertNone S) =
      phaseSign (f x w) * walsh (polarity x) S := by
  rw [walsh,prod_insertNone]
  rfl

theorem balanced_face (x : BitString (n+1)) (hx : inside x) :
    ∑ w, phaseSign (rows sat (n+1) x w) = 0 := by
  let f := fun w => phaseSign (rows sat (n+1) x w)
  have he : ∑ w, f w = ∑ w, -f w := by
    apply Fintype.sum_equiv (show Function.Involutive (toggle (0 : Fin (n+1)))
      from toggle_twice 0).toPerm
    intro w
    change f w = -f (toggle 0 w)
    simp [f, actual_on_face hx, toggle, flip_phase]
  rw [sum_neg_distrib] at he
  exact neg_eq_self.mp he.symm

theorem face_contribution (hn : 5 ≤ n) (x : BitString n) {S : Finset (Fin n)}
    (hs : exposed n ⊆ S) :
    (∑ w, walsh (readout (rows rival n) (x,w)) (insertNone S)) -
      (∑ w, walsh (readout (rows sat n) (x,w)) (insertNone S)) =
      if inside x then (2:ℂ)^n * direction S else 0 := by
  by_cases hx : inside x
  · cases n with
    | zero => omega
    | succ n =>
      rw [ite_eq_left hx]
      simp only [walsh_readout, rival_on_face hx, fixed_sign hn x hx hs,
        ← Finset.sum_mul, balanced_face x hx, zero_mul, sub_zero]
      simp [BitString]
  rw [ite_eq_right hx]
  simp only [walsh_readout,rival_off_face hx,sub_self]

theorem visible_signal (hn : 5 ≤ n) {S : Finset (Fin n)} (hs : exposed n ⊆ S) :
    walshMoment (readout (rows rival n)) univ (insertNone S) -
      walshMoment (readout (rows sat n)) univ (insertNone S) =
    (2:ℂ)^(n+(n/2-1)) * direction S := by
  rw [walshMoment,walshMoment,Fintype.sum_prod_type,Fintype.sum_prod_type,
    ← sum_sub_distrib]
  simp only [face_contribution hn _ hs]
  rw [← Finset.sum_filter,Finset.sum_const,face_count hn,nsmul_eq_mul,pow_add]
  push_cast
  ring

theorem missing_matching (hn : 5 ≤ n) {S : Finset (Fin n)} (hs : ¬exposed n ⊆ S) :
    matching (rows sat n) (rows rival n) S := by
  obtain ⟨j,hj,hi⟩ := Finset.not_subset.mp hs
  have hf := (exposed_iff hn j).mp hj
  cases n with
  | zero => omega
  | succ n =>
    rw [matching_iff]
    exact ⟨(interchange_involutive hf).toPerm,
      fun u => ⟨interchange_value j hf u,fun i ha => interchange_input j u
        (by rintro rfl; exact hi ha)⟩⟩

theorem signal (hn : 5 ≤ n) (S : Finset (Fin n)) :
    walshMoment (readout (rows rival n)) univ (insertNone S) -
      walshMoment (readout (rows sat n)) univ (insertNone S) =
      if exposed n ⊆ S then (2:ℂ)^(n+(n/2-1)) * direction S else 0 := by
  split
  · next h => exact visible_signal hn h
  next h =>
    exact sub_eq_zero.mpr (moment_of_balanced (missing_matching hn h) Set.Subset.rfl).symm

theorem rival_matching_iff (hn : 5 ≤ n) (S : Finset (Fin n)) :
    matching (rows sat n) (rows rival n) S ↔ ¬exposed n ⊆ S := by
  refine ⟨fun h hs => ?_,missing_matching hn⟩
  have he := visible_signal hn hs
  rw [moment_of_balanced h Set.Subset.rfl,sub_self] at he
  have hn' : direction S ≠ 0 := norm_ne_zero_iff.mp (by rw [direction_unit]; norm_num)
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) hn') he.symm

open FiniteField PowerSeries QGCT.Langlands

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

theorem exact_signal (hn : 5 ≤ n) (S : Finset (Fin n)) :
    ‖coeff 1 (wireL h s (readout (rows rival n)) (insertNone S)) -
      coeff 1 (wireL h t (readout (rows sat n)) (insertNone S))‖ =
      if exposed n ⊆ S then (Nat.card k : ℝ) * 2^(n+(n/2-1)) else 0 := by
  rw [coefficient_distance, signal hn]
  split <;> simp [direction_unit]

theorem required_marks (hn : 5 ≤ n) (S : Finset (Fin n)) :
    SimultaneousFrob h s (readout (rows sat n)) (readout (rows rival n)) (insertNone S) ↔
      ¬exposed n ⊆ S := by
  rw [simultaneous_iff, rival_matching_iff hn]

theorem selector_visible (hn : 5 ≤ n) (v : ℕ → Bool) (S : Finset (Fin n)) :
    ‖coeff 1 (wireL h s (readout (rows (pick sat rival (v n)) n)) (insertNone S)) -
      coeff 1 (wireL h t (readout (rows sat n)) (insertNone S))‖ =
      if v n = true ∧ exposed n ⊆ S then
        (Nat.card k : ℝ) * 2^(n+(n/2-1)) else 0 := by
  cases v n
  · simp [pick]
  simpa [pick] using exact_signal h s t hn S

theorem selector_hidden (v : ℕ → Bool) {S : Finset (Fin n)} (hs : S.card < n/2-1) :
    SimultaneousFrob h s (readout (rows sat n)) (readout (rows (pick sat rival (v n)) n))
      (insertNone S) := by
  rw [simultaneous_iff]
  cases v n
  · exact ⟨1, fun _ _ _ => rfl⟩
  exact rival_matching hs

/-- One common selector survives every finite horizon. Every finite section
lies in P and has the maximal number of new rank steps above length four. -/
theorem hidden_staircase :
    ∃ v, Rising sat rival 4 v ∧ selected sat rival v ∉ P encBits ∧
      (∀ d, ∃ D : Description, Section sat rival 4 v d D ∧ D.language ∈ P encBits ∧
        (∀ n ≤ 4+d, ∀ S : Finset (Fin n), S.card < n/2-1 →
          SimultaneousFrob h s (readout (rows sat n)) (readout (rows D n)) (insertNone S)) ∧
        ∀ c, cutoff D (4+d) ≤ c →
          (grid D c (4+d) ℂ).rank = (grid sat c 4 ℂ).rank + d) := by
  obtain ⟨v,hv⟩ := exact_advice
  refine ⟨v,hv,hv.outside sat_length rival_length,fun d => ?_⟩
  obtain ⟨D,hd⟩ := hv.2 d
  refine ⟨D,hd,hd.finite.2.mem_P,?_,fun _ hc => hv.exact_rank hd sat_length _ hc⟩
  intro n hn S hs
  rw [hd.rows_eq hn]
  exact selector_hidden h s v hs

end PrefixGeometry

end QGCT.Cycles
