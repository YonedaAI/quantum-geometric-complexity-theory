module

public import QGCT.Gap.SpectrumBits
public import QGCT.Gap.SpectrumClassification

/-!
# Realizing two spectra in space linear in their binary descriptions

The first generator list has length m and bit width k.
The second has length n and bit width l. Different widths
and different list lengths are allowed.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Spectrum

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m k b N l : ℕ}

namespace Bits

variable {a : Fin m → ℕ}

variable {c : Fin n → ℕ}

def generated (a : Fin m → ℕ) (N : ℕ) :=
  ∃ q : Fin m → ℕ, (∑ i, a i*q i) = N

theorem zero (a : Fin m → ℕ) : generated a 0 := ⟨fun _ => 0,by simp⟩

theorem positive (ha : ∀ i, a i < 2^k) (hp : ∃ i, 0 < a i) : (program a k).Positive := by
  obtain ⟨i,hi⟩ := hp
  exact ⟨a i,hi,(accepts ha _).mpr ⟨fun j => if i = j then 1 else 0,by simp [mul_ite]⟩⟩

abbrev Dim (m k n l : ℕ) :=
  Separate.Chain.Size (System.width (Vars m k) (Eqs m k)) + Network.Dim (Vars n l) (Eqs n l)

theorem size (m k n l : ℕ) :
    Dim m k n l = 68 + 85*m + 68*m*k + 60*n + 54*n*l := by
  simp only [Dim,Separate.Chain.Size,System.width,Network.Dim,var_count,eq_count]
  ring

theorem realize (ha : ∀ i, a i < 2^k) (hp : ∃ i, 0 < a i)
    (hc : ∀ i, c i < 2^l) (hq : ∃ i, 0 < c i) :
    ∃ F : Family (Dim m k n l),
      F.card ≤ 128 + 120*m + 96*m*k + 174*n + 156*n*l ∧
      maximumPrice (outputs F) = ↑(F.card + 49 + 55*m + 44*m*k + 58*n + 52*n*l : ℕ) ∧
      Realizes (outputs F) (generated a) (generated c) := by
  let A := program a k
  let B := program c l
  let D := A.table
  let G := Network.graph B
  have hu := A.table_positive (positive ha hp)
  have hv : B.Positive := positive hc hq
  have ht : maximumPrice (outputs (Block.direct D.family G.family)) = ↑(D.threshold+G.size) := by
    rw [Block.maximum,D.price_iff.mpr hu,Network.price B hv,Nat.cast_add]
  refine ⟨Block.direct D.family G.family,?_,?_,⟨D.threshold+G.size,ht⟩,?_,?_⟩
  · rw [Block.card]
    have h := D.count
    have g := Network.count B
    simp only [System.width,var_count,eq_count] at h g
    unfold G
    linarith
  · rw [ht,Nat.cast_inj,Table.threshold,Network.size,Block.card,Separate.Chain.index_size]
    simp only [System.width,var_count,eq_count]
    unfold G
    ring
  · intro R N
    rw [ExactAt,Polarity.reserve_original]
    change Block.Efficient (Block.direct D.family G.family) N ↔ _
    rw [Block.efficient,and_iff_left (Network.efficient B hv N),
      D.efficient hu,A.table_iff,generated]
    exact accepts ha N
  intro b
  by_cases hz : b = 0
  · subst b
    exact iff_of_true (price_zero _) (zero _)
  have h := Nat.pos_of_ne_zero hz
  rw [price_iff _ h]
  change Block.Attains (Block.direct D.family G.family) b ↔ _
  rw [Block.attains h,and_iff_right (D.budget hu h),Network.budget B hv h]
  exact accepts hc b


theorem single (d : ℕ) : generated (fun _ : Fin 1 => d) = (fun j => d ∣ j) := by
  funext j
  apply propext
  simp only [generated,Fintype.sum_unique]
  exact ⟨fun ⟨q,h⟩ => ⟨_,h.symm⟩,fun ⟨u,h⟩ => ⟨fun _ => u,h.symm⟩⟩

theorem principal {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    ∃ F : Family (335 + 68*Nat.log 2 d + 54*Nat.log 2 e),
      F.card ≤ 674 + 96*Nat.log 2 d + 156*Nat.log 2 e ∧
      maximumPrice (outputs F) = ↑(F.card + 258 + 44*Nat.log 2 d + 52*Nat.log 2 e : ℕ) ∧
      Realizes (outputs F) (fun N => d ∣ N) (fun b => e ∣ b) := by
  let k := Nat.log 2 d + 1
  let l := Nat.log 2 e + 1
  have hs : Dim 1 k 1 l = 335 + 68*Nat.log 2 d + 54*Nat.log 2 e := by
    rw [size]
    unfold k l
    ring
  rw [← hs]
  obtain ⟨F,hf,hp,hr⟩ := realize (a:=fun _ : Fin 1 => d) (c:=fun _ : Fin 1 => e)
    (k:=k) (l:=l) (fun _ => Nat.lt_pow_succ_log_self (by decide) d)
    ⟨0,hd⟩ (fun _ => Nat.lt_pow_succ_log_self (by decide) e) ⟨0,he⟩
  rw [single,single] at hr
  refine ⟨F,?_,?_,hr⟩
  · exact hf.trans_eq (by unfold k l; ring)
  rw [hp,Nat.cast_inj]
  unfold k l
  ring

end Bits


end QGCT.Gap.Cover.Spectrum
