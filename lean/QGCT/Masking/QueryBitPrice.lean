module

public import QGCT.Masking.QueryBitInvariant
public import QGCT.Gap.SupportTrim

/-!
# Classical submodular price of reading a transmission cutoff

The ordered coverage price charges all but one essential coordinate.
A nonmonotone classifier also incurs at least one inversion. These
charges can be combined without increasing the gate budget.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Batch QGCT.Voting Cslib.QueryComplexity Cslib.Circuits
open Cslib.Circuits.Boolean
open QGCT.Gap.Slices.Support
open QGCT.Gap.Slices (panel capped_certificate level slots slots_pos excess)
open scoped Classical

namespace Coherent.Binary

variable {n N m t : ℕ} (e : BitString n ≃ Fin N) {z : Fin m → BitString n}
  {u f g : BooleanFunction n} {R : BooleanFunction N}

theorem semantic_support (R : BooleanFunction N) : DependsOn R (↑(support R) : Set (Fin N)) :=
  fun _ _ h => agree (fun i hi => h i (mem_support.mpr hi))

theorem support_price (R : BooleanFunction N) :
    (#(support R):ℝ) ≤ 1 + maximumPrice {R} := by
  have hc : #(support R) ≤ 1 + #(covered {R}) := by
    have hu := support_le (Set.mem_singleton R)
    omega
  have hh := price_le_maximum (price N) Nat.one_pos {R}
  simp only [price,Nat.cast_one,div_one] at hh
  exact (show (#(support R):ℝ) ≤ 1 + #(covered {R}) by exact_mod_cast hc).trans
    (add_le_add_right hh _)

theorem partial_price (R : BooleanFunction N) (x : BitString N) :
    (certificateComplexityAt R x:ℝ) ≤ 1 + maximumPrice {R} := by
  have hu : IsCertificate R x (support R) := fun y h => semantic_support R h
  exact (Nat.cast_le.mpr (certificateComplexityAt_le hu)).trans (support_price R)

theorem certifier_price (hR : ∀ g, R (Table.encode e g) = true → (labelled u z).Below g t)
    (hx : ∃ x, R x = true) (hm : 0 < m) {α : ℝ} (ha : 0 ≤ α)
    (ht : (m:ℝ)^2 ≤ 2*2^n*α^(2*t)) :
    (1-α)*2^n < 1 + maximumPrice {R} :=
  (forces_low e hR hx.choose_spec hm ha ht).trans_le (partial_price R hx.choose)

theorem inversion_price (R : BooleanFunction N) :
    ((#(support R)-1 + level (decrease (panel {R})) : ℕ):ℝ) ≤ maximumPrice {R} := by
  let h := decrease (panel {R})
  obtain ⟨p,hp,he⟩ := capped_certificate (S := {R}) (h := h) rfl
  have hh := price_le_maximum (joint hp) (slots_pos h) {R}
  apply le_trans _ hh
  rw [le_div_iff₀ (by exact_mod_cast slots_pos h)]
  change ((↑(#(support R)-1 + level h : ℕ)):ℝ) * (slots h:ℝ) ≤
    ((#(covered {R}) * slots h + p.value {R} : ℕ):ℝ)
  rw [he]
  exact_mod_cast (show (#(support R)-1 + level h)*slots h ≤
      #(covered {R}) * slots h + (level h * slots h + excess h) by
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (support_le (Set.mem_singleton R)))
      (Nat.le_add_right _ _))

theorem inversion_drop {x y : BitString N} (h : x ≤ y) (hx : R x = true) (hy : R y = false) :
    (#(support R):ℝ) ≤ maximumPrice {R} := by
  have hc : [x,y].IsChain (· ≤ ·) := by simp [h]
  have hn : ¬ panel {R} x ≤ panel {R} y := by
    intro hu
    have he : R y = true := Bool.le_iff_imp.mp (hu ⟨R,rfl⟩) hx
    simp [hy] at he
  have hh : 1 ≤ decrease (panel {R}) := by
    simpa [chainDecrease,hn] using chainDecrease_le_decrease (panel {R}) hc
  have hl : 0 < level (decrease (panel {R})) := Nat.log_pos (by decide) (by omega)
  apply le_trans _ (inversion_price R)
  exact Nat.cast_le.mpr (by omega)

theorem Invariant.price (h : Invariant e R) (hf : R (Table.encode e f) = true)
    (hg : R (Table.encode e g) = false) (he : R ⊥ = R ⊤) :
    (N:ℝ) ≤ maximumPrice {R} := by
  have hd : (#(Gap.Slices.Support.support R):ℝ) ≤ maximumPrice {R} := by
    cases h₀ : R ⊥ with
    | false => exact inversion_drop le_top hf (he.symm.trans h₀)
    | true => exact inversion_drop bot_le h₀ hg
  rwa [h.support e hf hg (semantic_support _),card_univ,Fintype.card_fin] at hd

theorem low_extremes (D : Probe n m) (t : ℕ) : low e D t ⊥ = low e D t ⊤ := by
  have he : D.gain ((Table.encode e).symm ⊥) t = D.gain ((Table.encode e).symm ⊤) t := by
    rw [Probe.gain_expansion,Probe.gain_expansion]
    apply sum_congr rfl
    intro a _
    have h (x) : sign ((Table.encode e).symm ⊤ x) =
        -sign ((Table.encode e).symm ⊥ x) := by simp [Table.encode,sign]
    simp only [h,mul_neg,sum_neg_distrib,(even_two_mul t).neg_pow]
  apply decide_eq_decide.mpr
  simp only [Probe.Below,he]

theorem low_price (h : (labelled u z).Below g t) :
    (N:ℝ) ≤ maximumPrice {low e (labelled u z) t} :=
  (low_invariant e u z t).price e ((low_iff e _ _).mpr h)
    (g := u) (Bool.eq_false_iff.mpr (mt (low_iff e _ _).mp (labelled_high u z))) (low_extremes ..)

theorem low_gate_count (h : (labelled u z).Below g t) :
    N ≤ size (low e (labelled u z) t) :=
  Nat.cast_le (α := ℝ) |>.mp ((low_price e h).trans (maximum_complexity _))

end Coherent.Binary

end QGCT.Masking
