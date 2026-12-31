module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith

/-!
# Least period as the greatest common divisor of exact scales

A nonnegative subadditive function with a positive zero and
a recurrence by that zero beyond a known cutoff has a canonical
least eventual period. The least period works from the very
same cutoff and determines all subsequent zeros.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical
open Finset

variable {T d k m N : ℕ} {f g : ℕ → ℝ}

def Tail (f : ℕ → ℝ) (T d : ℕ) := ∀ N, T ≤ N → f (N+d) = f N

def index (f : ℕ → ℝ) := sInf {d : ℕ | 0 < d ∧ ∃ T, Tail f T d}

namespace Tail

theorem multiple (h : Tail f T d) (k : ℕ) : Tail f T (d*k) := by
  induction k with
  | zero => intro N _; simp
  | succ k ih =>
    intro N hn
    rw [Nat.mul_succ,← add_assoc,h _ (by omega),ih _ hn]

theorem cancel (hd : Tail f T d) (hk : Tail f T (k+d)) : Tail f T k := by
  intro N hn
  have h := hk N hn
  rw [← add_assoc,hd _ (by omega)] at h
  exact h

end Tail

structure Regular (f : ℕ → ℝ) (T : ℕ) : Prop where
  zero : f 0 = 0
  nonneg : ∀ N, 0 ≤ f N
  sub : ∀ a b, f (a+b) ≤ f a + f b
  witness : ∃ d, 0 < d ∧ f d = 0 ∧ Tail f T d

namespace Regular

variable (h : Regular f T)
include h

theorem multiple (hz : f d = 0) (k : ℕ) : f (d*k) = 0 := by
  induction k with
  | zero => simpa using h.zero
  | succ k ih =>
    rw [Nat.mul_succ]
    apply le_antisymm _ (h.nonneg _)
    have := h.sub (d*k) d
    linarith

theorem of_zero (hz : f k = 0) : Tail f T k := by
  intro N hn
  obtain ⟨d,hd,_,ht⟩ := h.witness
  have he := ht.multiple k N hn
  rw [show d*k = k + k*(d-1) by
    rw [mul_comm k (d-1),Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left k hd
    omega,← add_assoc] at he
  have := h.multiple hz (d-1)
  linarith [h.sub N k,h.sub (N+k) (k*(d-1))]

theorem zeros_of_tail {U : ℕ} (hk : Tail f U k) :
    ∃ a, U ≤ a ∧ f a = 0 ∧ f (a+k) = 0 := by
  obtain ⟨d,hd,hz,_⟩ := h.witness
  have ha := Nat.le_mul_of_pos_left U hd
  exact ⟨d*U,ha,h.multiple hz U,(hk _ ha).trans (h.multiple hz U)⟩

theorem of_difference (ha : f m = 0) (hb : f (m+k) = 0) : Tail f T k := by
  rw [add_comm] at hb
  exact (h.of_zero ha).cancel (h.of_zero hb)

theorem uniform {U : ℕ} (hk : Tail f U k) : Tail f T k := by
  obtain ⟨a,_,ha,hb⟩ := h.zeros_of_tail hk
  exact h.of_difference ha hb

theorem index_spec : 0 < index f ∧ Tail f T (index f) := by
  obtain ⟨d,hd,_,ht⟩ := h.witness
  have hm : 0 < index f ∧ ∃ U, Tail f U (index f) :=
    Nat.sInf_mem (s:={k : ℕ | 0 < k ∧ ∃ U, Tail f U k}) ⟨d,hd,T,ht⟩
  obtain ⟨hp,U,hu⟩ := hm
  exact ⟨hp,h.uniform hu⟩

theorem index_iff : Tail f T k ↔ index f ∣ k := by
  obtain ⟨hd,ht⟩ := h.index_spec
  constructor
  · intro hk
    have hm : Tail f T (k % index f) :=
      (ht.multiple (k/index f)).cancel (by rw [Nat.mod_add_div]; exact hk)
    apply Nat.dvd_iff_mod_eq_zero.mpr
    by_contra hn
    have hl : index f ≤ k % index f :=
      Nat.sInf_le (s:={k : ℕ | 0 < k ∧ ∃ U, Tail f U k})
        (m:=k % index f) ⟨Nat.pos_of_ne_zero hn,T,hm⟩
    exact (Nat.mod_lt k hd).not_ge hl
  rintro ⟨u,rfl⟩
  exact ht.multiple u

theorem index_dvd (hz : f k = 0) : index f ∣ k := h.index_iff.mp (h.of_zero hz)

theorem dvd_index (ha : ∀ m, f m = 0 → k ∣ m) : k ∣ index f := by
  obtain ⟨m,_,hm,hb⟩ := h.zeros_of_tail h.index_spec.2
  simpa using Nat.dvd_sub (ha _ hb) (ha _ hm)

theorem zero_iff (hk : T ≤ k) : f k = 0 ↔ index f ∣ k := by
  refine ⟨h.index_dvd,fun hd => ?_⟩
  obtain ⟨a,_,ha,hb⟩ := h.zeros_of_tail (h.index_iff.mpr hd)
  rw [← h.of_zero ha _ hk,add_comm,hb]


theorem add (hg : Regular g T) : Regular (fun k => f k + g k) T := by
  refine ⟨by rw [h.zero,hg.zero,add_zero],fun k => add_nonneg (h.nonneg _) (hg.nonneg _),
    fun a b => by linarith [h.sub a b,hg.sub a b],?_⟩
  obtain ⟨a,ha,hf,ht⟩ := h.witness
  obtain ⟨b,hb,hg',hs⟩ := hg.witness
  refine ⟨a*b,Nat.mul_pos ha hb,?_,?_⟩
  · rw [h.multiple hf b,mul_comm,hg.multiple hg' a,add_zero]
  intro N hn
  change f _ + g _ = f N + g N
  rw [ht.multiple b N hn,mul_comm a b,hs.multiple a N hn]

theorem index_add (hg : Regular g T) :
    index (fun k => f k + g k) = Nat.lcm (index f) (index g) := by
  have hs := h.add hg
  apply Nat.dvd_antisymm
  · apply hs.index_iff.mp
    intro N hn
    change f _ + g _ = f N + g N
    rw [h.index_iff.mpr (Nat.dvd_lcm_left _ _) N hn,
      hg.index_iff.mpr (Nat.dvd_lcm_right _ _) N hn]
  apply Nat.lcm_dvd
  · apply hs.dvd_index
    intro k hz
    exact h.index_dvd (k:=k) (by linarith [h.nonneg k,hg.nonneg k])
  apply hs.dvd_index
  intro k hz
  exact hg.index_dvd (k:=k) (by linarith [h.nonneg k,hg.nonneg k])

end Regular

end QGCT.Gap.Cover.Determinants
