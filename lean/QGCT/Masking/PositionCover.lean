module

public import QGCT.Masking.PositionAddress

/-!
# Finite covering lemmas for a universal family of position sets

Using only cardinalities, select lists of positions so that for each
prescribed collection of large subsets one list hits every member.
The list for a collection may depend on the collection, while the
finite menu of lists is fixed in advance.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Positions

variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]

theorem half_cover [Nonempty Y] {M : ℕ} (bad : I → Finset Y)
    (hb : ∀ i, 2 * (bad i).card ≤ Fintype.card Y) (hi : Fintype.card I < 2^M) :
    ∃ pick : Fin M → Y, ∀ i, ∃ j, pick j ∉ bad i := by
  classical
  by_contra! hh
  choose index hindex using hh
  let T := Σ i, (Fin M → bad i)
  let code (x : Fin M → Y) : T := ⟨index x,fun j => ⟨x j,hindex x j⟩⟩
  let decode (t : T) (j : Fin M) : Y := t.2 j
  have hinj : Function.Injective code :=
    (show Function.LeftInverse decode code by intro x; rfl).injective
  have hc := Fintype.card_le_of_injective code hinj
  simp only [T,Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hc
  have h₁ := Nat.mul_le_mul_left (2^M) hc
  rw [mul_sum] at h₁
  have h₂ : ∑ i, 2^M * (bad i).card^M ≤ Fintype.card I * Fintype.card Y ^ M := by
    calc
      _ ≤ ∑ _ : I, Fintype.card Y ^ M := sum_le_sum fun i _ => by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left (hb i) _
      _ = _ := by simp
  exact (Nat.mul_lt_mul_of_pos_right hi (by positivity : 0 < Fintype.card Y ^ M)).not_ge
    (h₁.trans h₂)

theorem first_terms {a b N : ℕ} (h : a+b ≤ N) (k : ℕ) :
    a^(k+1) + (k+1)*b*a^k ≤ N^(k+1) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    calc
      _ = (a^(k+1)+(k+1)*b*a^k)*a + b*a^(k+1) := by ring
      _ ≤ N^(k+1)*a + b*N^(k+1) := Nat.add_le_add (Nat.mul_le_mul_right _ ih)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = N^(k+1)*(a+b) := by ring
      _ ≤ N^(k+1)*N := Nat.mul_le_mul_left _ h
      _ = _ := (pow_succ _ _).symm

theorem miss_half {a b B N : ℕ} (h : a+b ≤ N) (hB : 0 < B) (hb : N ≤ B*b) :
    2*a^B ≤ N^B := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
  apply le_trans _ (first_terms h k)
  rw [two_mul]
  apply Nat.add_le_add_left
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ ((show a ≤ N by omega).trans hb)

def misses {L : ℕ} (S : Finset X) : Finset (Fin L → X) := by
  classical
  exact univ.filter fun z => ∀ i, z i ∉ S

@[simp] theorem mem_misses {L : ℕ} (S : Finset X) (z : Fin L → X) :
    z ∈ misses S ↔ ∀ i, z i ∉ S := by
  classical
  simp [misses]

theorem misses_bound {L : ℕ} (S : Finset X) :
    (misses (L := L) S).card ≤ (Fintype.card X - S.card)^L := by
  classical
  let embed (z : misses (L := L) S) (i : Fin L) : ↥Sᶜ :=
    ⟨z.val i,mem_compl.mpr ((mem_misses _ _).mp z.property i)⟩
  have he : Function.Injective embed := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_compl] using Fintype.card_le_of_injective embed he

variable {R B q : ℕ}

def fails (R : ℕ) (D : I → Finset X) (L : ℕ) : Finset (Fin L → X) := by
  classical
  exact (univ.filter fun i => R ≤ (D i).card).biUnion fun i => misses (D i)

theorem fails_half (D : I → Finset X) (hB : 0 < B) (hr : Fintype.card X ≤ B*R)
    (hi : Fintype.card I ≤ 2^q) :
    2 * (fails R D (B*(q+1))).card ≤ Fintype.card (Fin (B*(q+1)) → X) := by
  classical
  let N := Fintype.card X
  let L := B*(q+1)
  let S := univ.filter fun i => R ≤ (D i).card
  have hs : S.card ≤ 2^q := (card_le_univ S).trans hi
  have he (i : I) (h : i ∈ S) : 2^(q+1) * (misses (L := L) (D i)).card ≤ N^L := by
    have hh : N - (D i).card + R ≤ N := by
      have hh := (mem_filter.mp h).2
      have hm : (D i).card ≤ N := card_le_univ _
      omega
    apply (Nat.mul_le_mul_left _ (misses_bound _)).trans
    unfold L
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (miss_half hh hB hr) _
  have hh : 2^(q+1) * (fails R D L).card ≤ 2^q * N^L := by
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    apply (sum_le_sum he).trans
    rw [sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ hs
  rw [pow_succ,mul_assoc] at hh
  rw [Fintype.card_fun,Fintype.card_fin]
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

theorem universal_cover [Nonempty X] (D : Y → I → Finset X) {M : ℕ}
    (hB : 0 < B) (hr : Fintype.card X ≤ B*R) (hi : Fintype.card I ≤ 2^q)
    (hy : Fintype.card Y < 2^M) :
    ∃ pick : Fin M → Fin (B*(q+1)) → X, ∀ y, ∃ j, ∀ i, R ≤ (D y i).card →
      ∃ a, pick j a ∈ D y i := by
  classical
  obtain ⟨pick,hp⟩ := half_cover (fun y => fails R (D y) (B*(q+1)))
    (fun y => fails_half _ hB hr hi) hy
  refine ⟨pick,fun y => ?_⟩
  obtain ⟨j,hj⟩ := hp y
  refine ⟨j,fun i hi => ?_⟩
  by_contra! hn
  exact hj (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,(mem_misses _ _).mpr hn⟩)

end Positions

end QGCT.Masking
