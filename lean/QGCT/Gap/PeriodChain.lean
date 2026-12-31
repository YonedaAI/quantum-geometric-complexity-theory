module

public import QGCT.Gap.SpectrumBasis

/-!
# A finite criterion for eventual periodicity

For a bounded subadditive defect, small zero-cost
decrements above a cutoff imply effective periodicity.
The argument also works when boundedness is assumed
only at the endpoint whose value is to be reduced.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical
open Finset

variable {X T D H d : ℕ} {f : ℕ → ℕ}

structure Decrements (f : ℕ → ℕ) (T D H : ℕ) : Prop where
  zero : f 0 = 0
  sub : ∀ m n, f (m+n) ≤ f m + f n
  peel : ∀ X, f X ≤ H → T < X →
    ∃ k, 0 < k ∧ k ≤ D ∧ k < X ∧ f k = 0 ∧ f (X-k) = f X

namespace Decrements

variable (h : Decrements f T D H)
include h

theorem chain (hX : f X ≤ H) (k : ℕ) (ht : T + k*D < X) :
    ∃ s : Finset ℕ, s.card = k+1 ∧ ∀ y ∈ s, y ≤ X ∧ f y = f X ∧ f (X-y) = 0 := by
  induction k generalizing X with
  | zero => exact ⟨{X},by simp [h.zero]⟩
  | succ k ih =>
    rw [Nat.succ_mul] at ht
    obtain ⟨u,hu,hb,hl,hz,he⟩ := h.peel X hX (by omega)
    obtain ⟨s,hs,hg⟩ := ih (X:=X-u) (he.trans_le hX) (by omega)
    have hn : X ∉ s := by
      intro hm
      have := (hg X hm).1
      omega
    refine ⟨insert X s,by rw [card_insert_of_notMem hn,hs],?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · simp [h.zero]
    obtain ⟨ha,hc,hd⟩ := hg y hy
    refine ⟨by omega,hc.trans he,?_⟩
    have hm := h.sub u (X-u-y)
    rw [show u+(X-u-y) = X-y by omega,hz,hd] at hm
    omega

theorem multiple (hd : f d = 0) (k : ℕ) : f (d*k) = 0 := by
  induction k with
  | zero => simpa using h.zero
  | succ k ih =>
    rw [Nat.mul_succ]
    have := h.sub (d*k) d
    omega

omit h in
theorem factor {x y : ℕ} (hlt : y < x) (he : x%d = y%d) :
    ∃ k, x = y + d + d*k := by
  have hx := Nat.mod_add_div x d
  have hy := Nat.mod_add_div y d
  have hs : d*(x/d-y/d) = x-y := by rw [Nat.mul_sub]; omega
  cases hk : x/d-y/d with
  | zero => rw [hk,mul_zero] at hs; omega
  | succ k =>
    rw [hk,Nat.mul_succ] at hs
    exact ⟨k,by omega⟩

theorem reduce (hd : 0 < d) (hz : f d = 0)
    (hX : f X ≤ H) (ht : T + d*D < X) : f (X-d) ≤ f X := by
  obtain ⟨s,hs,hg⟩ := h.chain hX d ht
  have hm : Set.MapsTo (fun x => x%d) (↑s) ↑(range d) :=
    fun x _ => mem_range.mpr (Nat.mod_lt _ hd)
  obtain ⟨x,hx,y,hy,hne,he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (by rw [card_range,hs]; omega) hm
  have aux (a b : ℕ) (ha : a ∈ s) (hb : b ∈ s) (hl : b < a)
      (hr : a%d = b%d) : f (X-d) ≤ f X := by
    obtain ⟨k,hk⟩ := factor hl hr
    obtain ⟨hle,_,h₁⟩ := hg a ha
    have h₂ := (hg b hb).2.1
    rw [show X-d = (X-a) + (b+d*k) by omega]
    have := h.sub (X-a) (b+d*k)
    have := h.sub b (d*k)
    have := h.multiple hz k
    omega
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact aux y x hy hx hlt he.symm
  exact aux x y hx hy hgt he

theorem periodic (hd : 0 < d) (hz : f d = 0)
    (hX : f (X+d) ≤ H) (ht : T + d*D < X+d) : f (X+d) = f X := by
  have hl := h.reduce hd hz hX ht
  rw [Nat.add_sub_cancel] at hl
  have hu := h.sub X d
  omega

end Decrements

end QGCT.Gap.Cover.Determinants
