module

public import QGCT.Masking.QueryLocalBlocks

/-!
# Logarithmic prices and weighted summaries for powered moments

The comparison is uniform in the query order and row family.
It requires the translates as rows, a positive cycle count, at
most twice the native row count and a bound on tuple overhead.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands.Arithmetic Filter
open scoped Classical

namespace Coherent.PlaceGram

open Witness Leading

variable {K P p r n s q c : ℕ}

theorem mask_restrict (hn : 0 < n) (q : ℕ) :
    #(masks n q) ≤ 2^(2*q)*#(masks (n-1) q) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact mask_half j q

theorem estimate {ι : Type*} [Fintype ι]
    {R : BooleanFunction (p+r) → ι → BooleanFunction (p+r)} {D : Data (p+r) q}
    (h : Interior K p r s) (hk : 15*(P+1) ≤ K)
    (hl : Sparse (p+r) s (quota (2*P+1) p s r))
    (ha : Available R) (hd : Realizes R c D)
    (hi : Fintype.card ι ≤ 2^(p+r+1)) (hc : 0 < c) (hu : c*(p+r+1) ≤ s) :
    Bounds P (p*s) #(masks (p+r) q) (Witness.gram D (Table.circuits (p+r) s)).rank := by
  let F := Table.circuits (p+r) s
  let t := quota (2*P+1) p s r
  have hn : 0 < p+r := h.band.pos.trans_le (Nat.le_add_right ..)
  have hs : p+r+1 ≤ s := by have := h.size; omega
  have hk' : 8*(P+1) ≤ K := by omega
  refine ⟨(Witness.gram D F).rank_le_card_width.trans_eq (Fintype.card_coe _),
    ⟨(p+15)*s,?_,hd.circuit hi hu hs h.lower h.upper⟩,?_⟩
  · linarith only [Nat.mul_le_mul_right s ((show 15*P ≤ K by omega).trans h.kp)]
  rcases le_total q t with hq|hq
  · have hw := ha.half hd hc hn (le_refl q) (hl.mono hq)
    have he := (block_count h hk' hq).trans hw
    have hx := Nat.mul_le_mul_right q (block_large h hk').2
    exact Or.inl ⟨2*q,(Nat.pow_le_pow_right (by decide) (by linarith only [hx])).trans he,
      (mask_restrict hn q).trans (Nat.mul_le_mul_left _ hw)⟩
  have hw := ha.half hd hc hn hq hl
  exact Or.inr ⟨block p r*t,block_floor h hk' rfl,(block_count h hk' (le_refl t)).trans hw⟩

structure Profile (P s : ℕ) (D : Data n q) : Prop where
  bounds : Bounds P (Nat.log 2 s*s) #(masks n q) (Witness.gram D (Table.circuits n s)).rank
  enough : limit P (Nat.log 2 s) s (n-Nat.log 2 s) ≤ q →
    2^(Nat.log 2 s*s) ≤ #(masks n q)
  atoms : 2^(Nat.log 2 s*s) ≤ #(masks n q) → ∀ G w, Cubature D (Table.circuits n s) G w →
    2^(P*(Nat.log 2 s*s)) ≤ #G^(P+1)

theorem profiles (hP : 0 < P) :
    ∃ j : ℕ, 0 < j ∧ ∀ n, 32 ≤ n → ∀ s, n^j ≤ s → s*n^j ≤ 2^n →
      ∀ {ι : Type*} [Fintype ι] {R : BooleanFunction n → ι → BooleanFunction n}
        {q c : ℕ} {D : Data n q}, Available R → Realizes R c D →
        Fintype.card ι ≤ 2^(n+1) → 0 < c → c*(n+1) ≤ s → Profile P s D := by
  obtain ⟨K,hK,h₁,h₂⟩ := ((eventually_ge_atTop (32*(P+1))).and
    ((Interior.lower_cutoffs (by omega : 0 < 2*P+1)).and
      (Interior.lower_cutoffs (by omega : 0 < 2*(2*P+1)+1)))).exists
  refine ⟨2*K,by omega,?_⟩
  intro n hn s hs hu ι _ R q c D ha hd hi hc he
  obtain ⟨p,r,rfl,hp,hr,h⟩ := interior_of_power hn (by omega) hs hu
  constructor
  · rw [hp]
    exact estimate h (by omega) (h₁ _ _ _ h).2 ha hd hi hc he
  · rw [hr,hp]
    exact fun hq => h.dimension (by omega) hP hq
  rw [hp]
  intro hh G w hw
  have hb := estimate h (by omega) (h₂ _ _ _ h).2 ha hd hi hc he
  have ht : 2*(P+1) ≤ p := (show 2*(P+1) ≤ K by omega).trans h.kp
  exact hb.atoms hh (Nat.mul_le_mul_right s ht) (hd.summary hi he hw)

end Coherent.PlaceGram

end QGCT.Masking
