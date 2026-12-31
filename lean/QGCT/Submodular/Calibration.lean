module

public import QGCT.Submodular.Workspace

/-!
# Calibration of the counting construction

The same price is high on most truth tables but gives strictly less
than two gate units to every target of complexity at most M. Above
that threshold it tests the space required by short derivations.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Balance

variable {n M B L : ℕ} {k : Tables n → ℕ}
   {hB : 1 ≤ B} {hM : M ≤ B}
   {br : ∀ s : Tables n, s.card < M → (moves s).card ≤ B}

theorem run_bound (hm : 4 ≤ M) (hl : 1 ≤ L)
    (hk : (poolSystem moves hB hM br).Code ∅ L k)
    (f : BooleanFunction n) {g : ℕ} (hr : Run moves M g (paid {f})) :
    (high_of_code moves hB hM br hk).price.value {f} ≤ (2*g+2*M)*L := by
  change repair M L k (paid {f}) - repair M L k ∅ ≤ _
  by_cases hf : f ∈ projections n
  · have hp : paid {f} = ∅ := by
      ext x
      simp [mem_paid]
      rintro rfl
      exact (mem_projections _).mp hf
    rw [hp, Nat.sub_self]
    exact Nat.zero_le _
  have h := hr.cost hk
  have hb : k ∅ ≤ L*M^2 := hk.base.trans (by nlinarith)
  have he : repair M L k ∅ = k ∅ := by
    simp [repair, raw, area, min_eq_right hb]
  rw [paid_singleton hf] at h ⊢
  have hu : repair M L k {f} ≤ k {f} + L * (2*M) := by
    refine (min_le_right _ _).trans ?_
    unfold raw
    rw [card_singleton]
    apply Nat.add_le_add_left
    simpa only [area, Nat.sub_zero, Nat.sub_self, Nat.mul_zero, zero_add] using
      area_upper (L := L) (show 0 < M from by omega)
  rw [he, Nat.add_mul, mul_comm (2*M)]
  omega

theorem calibrated (n : ℕ) (hm : 4 ≤ M) (hl : 1 ≤ L)
    (h : 160 * (M+n)^2 ≤ 2^L) :
    ∃ p : SubmodPrice n (L*(2*M+1)),
      (univ.filter fun f => 4*p.value {f} < M*(L*(2*M+1))).card ≤ n+2^(L*M^2) ∧
      ∀ (f : BooleanFunction n) {g}, Run moves M g (paid {f}) →
        p.value {f} ≤ (2*g+2*M)*L := by
  let B := 5*(M+n)^2
  have hb : M ≤ B := by
    have hp : 0 < M+n := by omega
    exact le_trans (Nat.le_add_right _ n)
      ((show M+n ≤ (M+n)^2 from by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hp).trans
        (Nat.le_mul_of_pos_left _ (by decide)))
  have hp : 1 ≤ B := by omega
  have hd : 32*B ≤ 2^L := by unfold B; rw [← Nat.mul_assoc]; exact h
  have hs (s : Tables n) (hs : s.card < M) : (moves s).card ≤ B := branches s hs
  obtain ⟨k,hk⟩ := (poolSystem moves hp hb hs).code_exists ∅ (by exact_mod_cast hp)
    (L := L) (by exact_mod_cast hd)
  exact ⟨_,(high_of_code moves hp hb hs hk).unusual hm hl,fun f _ hr => run_bound hm hl hk f hr⟩

theorem calibrated_near_sqrt {n : ℕ} (hn : 10 ≤ n) :
    ∃ p : SubmodPrice n (budget n),
      (univ.filter fun f => 4*p.value {f} < width n * budget n).card ≤ n+2^(2^n/2) ∧
      (∀ f : BooleanFunction n, complexity interpretation (single f) ≤ width n →
        p.value {f} < 2*budget n) ∧
      ∀ f : BooleanFunction n, width n * budget n ≤ 4*p.value {f} →
        ∀ g, Run moves (width n) g (paid {f}) → width n * (2*width n+1) ≤ 8*(g+width n) := by
  obtain ⟨p,hp,h⟩ := calibrated n (width_lower hn) (show 1 ≤ n+10 by omega)
    (branch_width (by omega))
  refine ⟨p,hp.trans (Nat.add_le_add_left
    (Nat.pow_le_pow_right (by decide) (width_upper n)) _),?_,?_⟩
  · intro f hf
    apply (h f (run_cost f hf)).trans_lt
    unfold budget
    rw [mul_comm _ (n+10), ← Nat.mul_assoc, mul_comm (n+10), Nat.mul_assoc]
    nlinarith only [Nat.mul_le_mul_right (n+10) hf, Nat.zero_le n]
  · intro f hf g hr
    have hu := hf.trans (Nat.mul_le_mul_left 4 (h f hr))
    unfold budget at hu
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n+10 by omega)
    linarith only [hu]

end QGCT.Balance
