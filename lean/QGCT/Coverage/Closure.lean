module

public import QGCT.Coverage.Translation

/-!
# The middle density test

Small losses under affine translations and the product test force a
collection of translations to be closed under NAND. Completeness of
the Boolean basis then conflicts with the average loss.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Coverage

variable {n : ℕ}

theorem nand_complete (S : Pool n) (h : ∀ i, coord i ∈ S) (ht : (fun _ => true) ∈ S)
    (nand : ∀ f ∈ S, ∀ g ∈ S, negMeet f g ∈ S) (f : Fn n) : f ∈ S := by
  have hn (a : Fn n) (ha : a ∈ S) : (fun x => !a x) ∈ S := by
    have eq : negMeet a a = fun x => !a x := by funext x; simp [negMeet]
    exact eq ▸ nand a ha a ha
  have hand (a b : Fn n) (ha : a ∈ S) (hb : b ∈ S) : (fun x => a x && b x) ∈ S := by
    simpa [negMeet] using hn _ (nand a ha b hb)
  have hor (a b : Fn n) (ha : a ∈ S) (hb : b ∈ S) : (fun x => a x || b x) ∈ S := by
    have eq : negMeet (fun x => !a x) (fun x => !b x) = fun x => a x || b x := by
      funext x
      simp [negMeet, Bool.not_and]
    exact eq ▸ nand _ (hn a ha) _ (hn b hb)
  have gate (o : Op) (v : Fin (signature.Arity o) → Fn n) (hv : ∀ i, v i ∈ S) :
      applyGate o v ∈ S := by
    cases o with
    | const b => cases b; exact hn _ ht; exact ht
    | not => exact hn _ (hv 0)
    | and => exact hand _ _ (hv 0) (hv 1)
    | or => exact hor _ _ (hv 0) (hv 1)
  have all {g : ℕ} (c : Program signature n g) :
      ∀ w, c.wireFunction interpretation w ∈ S := by
    induction c with
    | empty =>
      intro w
      cases w with
      | input i => exact h i
      | gate i => exact Fin.elim0 i
    | @gate g c line ih =>
      intro w
      cases w with
      | input i => exact h i
      | gate i =>
        induction i using Fin.lastCases with
        | last =>
          rw [Program.wireFunction_gate, Program.gateFunction_gate_last]
          exact gate line.op (fun i => c.wireFunction interpretation (line.wires i))
            (fun i => ih (line.wires i))
        | cast j =>
          rw [Program.wireFunction_gate, Program.gateFunction_gate_castSucc]
          exact ih (.gate j)
  obtain ⟨_, c, hc⟩ := pool_feasible ({f} : Pool n)
  obtain ⟨w, hw⟩ := hc (Set.mem_singleton f)
  exact hw ▸ all c w

/-- A translation of small loss is stable under multiplication by
another such translation if the product test is small. -/
theorem meet_gap_le {A : Pool n} (hα : 1/2 ≤ density A) (hd : productGap A ≤ 1/512)
    (t u : Fn n) (ht : gap A t ≤ 1/8) (hu : gap A u ≤ 1/8) :
    gap A (meet t u) ≤ 1/18 := by
  have ht' : 3/8 ≤ density A - gap A t := by linarith
  have hu' : 3/8 ≤ density A - gap A u := by linarith
  have hmin := mul_le_mul_of_nonneg_right (mul_le_mul ht' hu' (by norm_num)
    (by linarith : 0 ≤ density A - gap A t)) (gap_nonneg A (meet t u))
  linarith only [hmin, product_bound A t u, hd]

/-- The three alternatives are deterministic statements about a single collection A. -/
theorem middle_density {A : Pool n} (hlo : 1/2 ≤ density A) (hhi : density A ≤ 3/4) :
    1/512 < productGap A ∨ 1/16 < gap A (fun _ => true) ∨ ∃ i, 1/16 < gap A (coord i) := by
  by_contra! h
  obtain ⟨hd, ht, hcoord⟩ := h
  have hc (f : Fn n) : gap A f ≤ 1/8 := by
    apply nand_complete {t | gap A t ≤ 1/8} _ _ _ f
    · exact fun i => (hcoord i).trans (by norm_num)
    · exact ht.trans (by norm_num)
    · intro t h1 u h2
      change gap A (negMeet t u) ≤ 1/8
      rw [negMeet_eq]
      linarith only [gap_subadd A (meet t u) (fun _ => true), ht,
        meet_gap_le hlo hd t u h1 h2]
  have hm : density A * (1 - density A) ≤ 1/8 := by
    rw [← gap_mean]
    exact expect_le univ_nonempty fun i _ => hc i
  nlinarith only [hm, hlo, hhi]

/-- A missing target is rejected by a random XOR of two elements of a
dense collection with probability at least one half. -/
theorem target_test {A : Pool n} (h : 3/4 ≤ density A) (f : Fn n) :
    miss A f ≤ 2 * 𝔼 g, event A g (plus g f) f := by
  by_cases hf : f ∈ A
  · rw [miss, ind_not _ (not_not.mpr hf)]
    exact mul_nonneg (by norm_num) (expect_nonneg fun _ _ => ind_nonneg _)
  have ha : 𝔼 g, (ind (g ∈ A) + ind (plus g f ∈ A) - 1) ≤
      𝔼 g, event A g (plus g f) f := by
    apply expect_le_expect
    intro g _
    by_cases hg : g ∈ A <;> by_cases hh : plus g f ∈ A <;> norm_num [event, ind, hg, hh, hf]
  rw [expect_sub_distrib, expect_add_distrib, Fintype.expect_const, shift_avg f (fun g => ind (g ∈ A))] at ha
  rw [miss, ind_of _ hf]
  unfold density at h
  linarith only [h, ha]

end QGCT.Coverage
