module

public import QGCT.BooleanSemantics.CycleImages
public import QGCT.BooleanSemantics.Hamiltonian
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Rectangles for cycle recognition and Hamiltonian existence

For an arbitrary split of the input arcs, an accepting rectangle containing
cycle matrices determines both the tails and the heads of the first party's
arcs in every such cycle. This uses only the acceptance of exact cycles and
the presence of a cycle in every accepted input.

For a split by rows, every other block of heads of the same size occurs.
Thus a split into `k` and `m - k` rows requires at least `choose m k - 1`
rectangles. For a balanced split into `n` and `n` rows, the number of bits
is at least `2*n - 2 - (Nat.clog 2 n) / 2`.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Equiv Finset Cslib
open Cslib.Circuits.IncidenceCNF (cycleFn)
open Cslib.ForMathlib.Equiv.Perm (matrixBits matrixBits_finProdFinEquiv)

variable {n m b : ℕ} {κ : Type*}

/-- Keep the coordinates of `x` in `D` and those of `y` elsewhere. -/
def mix (D : Finset (Fin n)) (x y : BitString n) : BitString n :=
  fun i => if i ∈ D then x i else y i

/-- A cover by accepting rectangles indexed by `κ`. Each rectangle is closed
under crossing the two parts of its inputs. -/
def RectangleCover (D : Finset (Fin n)) (f : BooleanFunction n) (κ : Type*) : Prop :=
  ∃ r : κ → BitString n → Prop,
    (∀ x, f x = true ↔ ∃ k, r k x) ∧ ∀ k x y, r k x → r k y → r k (mix D x y)

/-- Local predicates are unrestricted and may quantify over private witnesses. -/
theorem RectangleCover.of_local {D : Finset (Fin n)} {f : BooleanFunction n}
    (P : κ → (↥D → Bool) → Prop) (Q : κ → (↥(Dᶜ) → Bool) → Prop)
    (h : ∀ x, f x = true ↔ ∃ k, P k (fun i => x i) ∧ Q k (fun i => x i)) :
    RectangleCover D f κ := by
  refine ⟨fun k x => P k (fun i => x i) ∧ Q k (fun i => x i), h, ?_⟩
  intro k x y hx hy
  have hL : (fun i : ↥D => mix D x y i) = (fun i : ↥D => x i) := by
    funext i
    simp [mix, i.property]
  have hR : (fun i : ↥(Dᶜ) => mix D x y i) = (fun i : ↥(Dᶜ) => y i) := by
    funext i
    simp [mix, mem_compl.mp i.property]
  rw [hL, hR]
  exact ⟨hx.1, hy.2⟩

/-- The left party's tail set on a permutation matrix. -/
def tails (D : Finset (Fin (m * m))) (σ : Perm (Fin m)) : Finset (Fin m) :=
  univ.filter (fun i => finProdFinEquiv (i, σ i) ∈ D)

/-- The two blocks determined by the left party's arcs. -/
def blocks (D : Finset (Fin (m * m))) (σ : Perm (Fin m)) :
    Finset (Fin m) × Finset (Fin m) :=
  (tails D σ, (tails D σ).image σ)

@[simp] theorem mem_tails {D : Finset (Fin (m * m))} {σ : Perm (Fin m)} {i : Fin m} :
    i ∈ tails D σ ↔ finProdFinEquiv (i, σ i) ∈ D := by
  simp [tails]

variable {D : Finset (Fin (m * m))} {σ τ : Perm (Fin m)}

/-- A Hamiltonian crossing cannot omit a row or a column of the second
permutation matrix. Both blocks must therefore be contained in the first pair. -/
theorem blocks_le_of_mix
    (h : directedHamiltonian m (mix D (matrixBits σ) (matrixBits τ)) = true) :
    blocks D τ ≤ blocks D σ := by
  obtain ⟨π, _, hπ⟩ := directedHamiltonian_iff.mp h
  have hrow (i : Fin m) :
      (finProdFinEquiv (i, π i) ∈ D ∧ σ i = π i) ∨
      (finProdFinEquiv (i, π i) ∉ D ∧ τ i = π i) := by
    specialize hπ i
    simp only [mix, matrixBits_finProdFinEquiv] at hπ
    split_ifs at hπ with hi
    · exact Or.inl ⟨hi, of_decide_eq_true hπ⟩
    · exact Or.inr ⟨hi, of_decide_eq_true hπ⟩
  constructor
  · intro i hi
    rcases hrow i with ⟨hD, he⟩ | ⟨hD, he⟩
    · exact mem_tails.mpr (he.symm ▸ hD)
    · exact (hD (he ▸ mem_tails.mp hi)).elim
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    obtain ⟨k, hk⟩ := π.surjective (τ i)
    rcases hrow k with ⟨hD, he⟩ | ⟨hD, he⟩
    · exact mem_image.mpr ⟨k, mem_tails.mpr (he.symm ▸ hD), he.trans hk⟩
    · obtain rfl := τ.injective (he.trans hk)
      exact (hD (he ▸ mem_tails.mp hi)).elim

/-- Neither crossing can be Hamiltonian in both directions unless the
two blocks agree. The split `D` is arbitrary. -/
theorem blocks_eq_of_mix
    (h : directedHamiltonian m (mix D (matrixBits σ) (matrixBits τ)) = true)
    (h' : directedHamiltonian m (mix D (matrixBits τ) (matrixBits σ)) = true) :
    blocks D σ = blocks D τ :=
  le_antisymm (blocks_le_of_mix h') (blocks_le_of_mix h)

/-- A predicate between exact-cycle recognition and Hamiltonian existence. -/
def CycleSandwich (f : BooleanFunction (m * m)) : Prop :=
  (∀ x, cycleFn m x = true → f x = true) ∧
  (∀ x, f x = true → directedHamiltonian m x = true)

theorem cycleFn_sandwich (m : ℕ) : CycleSandwich (cycleFn m) :=
  ⟨fun _ h => h, fun x h => upward_iff.mpr ⟨x, h, Subset.rfl⟩⟩

theorem directedHamiltonian_sandwich (m : ℕ) : CycleSandwich (directedHamiltonian m) :=
  ⟨(cycleFn_sandwich m).2, fun _ h => h⟩

variable {f : BooleanFunction (m * m)}

/-- A fooling set criterion for every arc partition. -/
theorem RectangleCover.blocks_le [Fintype κ] (hc : RectangleCover D f κ)
    (hf : CycleSandwich f) {α : Type*} [Fintype α] (C : α → Perm (Fin m))
    (hC : ∀ a, (C a).IsCycleOn Set.univ)
    (hinj : Function.Injective (fun a => blocks D (C a))) :
    Fintype.card α ≤ Fintype.card κ := by
  obtain ⟨r, hr, hm⟩ := hc
  have hex (a : α) : ∃ k, r k (matrixBits (C a)) := by
    apply (hr _).mp
    apply hf.1
    simp only [cycleFn, decide_eq_true_eq]
    exact ⟨C a, hC a, rfl⟩
  choose k hk using hex
  apply Fintype.card_le_of_injective k
  intro a b hab
  have hb : r (k a) (matrixBits (C b)) := hab.symm ▸ hk b
  exact hinj (blocks_eq_of_mix (hf.2 _ ((hr _).mpr ⟨_, hm _ _ _ (hk a) hb⟩))
    (hf.2 _ ((hr _).mpr ⟨_, hm _ _ _ hb (hk a)⟩)))

/-- A split by tails, including the diagonal coordinates. -/
def rowSplit (A : Finset (Fin m)) : Finset (Fin (m * m)) :=
  univ.filter (fun i => (finProdFinEquiv.symm i).1 ∈ A)

@[simp] theorem tails_rowSplit (A : Finset (Fin m)) (σ : Perm (Fin m)) :
    tails (rowSplit A) σ = A := by
  ext i
  simp only [mem_tails, rowSplit, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]

/-- Every same-size block of heads other than the original row block occurs.
Hence each such block requires a distinct label. -/
theorem RectangleCover.row_choose_le [Fintype κ] {A : Finset (Fin m)}
    (hc : RectangleCover (rowSplit A) f κ) (hf : CycleSandwich f) :
    m.choose A.card - 1 ≤ Fintype.card κ := by
  let S := (univ.powersetCard A.card).erase A
  have hex (T : ↥S) : ∃ σ : Perm (Fin m), σ.IsCycleOn Set.univ ∧ A.image σ = T.val := by
    obtain ⟨hne, hT⟩ := mem_erase.mp T.property
    exact exists_cycle_image A T.val (mem_powersetCard.mp hT).2 hne
  choose C hC him using hex
  have hinj : Function.Injective (fun T => blocks (rowSplit A) (C T)) := by
    intro T U he
    have h := congrArg Prod.snd he
    apply Subtype.ext
    simpa only [blocks, tails_rowSplit, him] using h
  have hA : A ∈ univ.powersetCard A.card := mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
  have h := hc.blocks_le hf C hC hinj
  rw [Fintype.card_coe, show S = (univ.powersetCard A.card).erase A from rfl, card_erase_of_mem hA,
    card_powersetCard, card_univ, Fintype.card_fin] at h
  exact h

/-- A square-root lower bound for the central binomial coefficient, stated
after squaring so that all calculations are in natural numbers. -/
theorem pow_le_mul_centralBinom_sq (n : ℕ) (hn : 1 ≤ n) :
    16 ^ n ≤ 4 * n * n.centralBinom ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_succ n)
    calc
      (n + 1) * 16 ^ (n + 1) = (n + 1) * 16 * 16 ^ n := by ring
      _ ≤ (n + 1) * 16 * (4 * n * n.centralBinom ^ 2) := Nat.mul_le_mul_left _ ih
      _ ≤ (n + 1) * 16 * (4 * n * n.centralBinom ^ 2) + 16 * n.centralBinom ^ 2 :=
        Nat.le_add_right _ _
      _ = 4 * (2 * (2 * n + 1) * n.centralBinom) ^ 2 := by ring
      _ = 4 * ((n + 1) * (n + 1).centralBinom) ^ 2 := by rw [Nat.succ_mul_centralBinom_succ]
      _ = (n + 1) * (4 * (n + 1) * (n + 1).centralBinom ^ 2) := by ring

/-- Counting `centralBinom n - 1` distinct labels already forces almost
`2*n` bits. The logarithmic correction has coefficient one half. -/
theorem bits_of_centralBinom_le (h : n.centralBinom - 1 ≤ 2 ^ b) :
    2 * n ≤ b + 2 + Nat.clog 2 n / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hb : n.centralBinom ≤ 2 ^ (b + 1) := by
    rw [pow_succ]
    have : 0 < 2 ^ b := Nat.pow_pos (by decide)
    omega
  have hpow : 2 ^ (4 * n) ≤ 2 ^ (2 + Nat.clog 2 n + (b + 1) * 2) := by
    calc
      2 ^ (4 * n) = 16 ^ n := by rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by rfl]
      _ ≤ 4 * n * n.centralBinom ^ 2 := pow_le_mul_centralBinom_sq n hn
      _ ≤ 4 * 2 ^ Nat.clog 2 n * (2 ^ (b + 1)) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _))
          (Nat.pow_le_pow_left hb _)
      _ = 2 ^ (2 + Nat.clog 2 n + (b + 1) * 2) := by
        rw [pow_add _ (2 + Nat.clog 2 n), pow_add _ 2 (Nat.clog 2 n),
          pow_mul, show (2 : ℕ) ^ 2 = 4 by rfl]
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

/-- Balanced row partitions require linearly many shared bits, even with
unrestricted local logic and existential witnesses. -/
theorem RectangleCover.balanced_rows {A : Finset (Fin (2 * n))}
    {g : BooleanFunction ((2 * n) * (2 * n))}
    (hc : RectangleCover (rowSplit A) g (BitString b)) (hf : CycleSandwich g)
    (hA : A.card = n) : 2 * n ≤ b + 2 + Nat.clog 2 n / 2 := by
  apply bits_of_centralBinom_le
  have h := hc.row_choose_le hf
  rw [hA] at h
  simpa only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.centralBinom_eq_two_mul_choose] using h

theorem RectangleCover.cycleFn_bits {A : Finset (Fin (2 * n))}
    (hc : RectangleCover (rowSplit A) (cycleFn (2 * n)) (BitString b))
    (hA : A.card = n) : 2 * n ≤ b + 2 + Nat.clog 2 n / 2 :=
  hc.balanced_rows (cycleFn_sandwich _) hA

theorem RectangleCover.directedHamiltonian_bits {A : Finset (Fin (2 * n))}
    (hc : RectangleCover (rowSplit A) (directedHamiltonian (2 * n)) (BitString b))
    (hA : A.card = n) : 2 * n ≤ b + 2 + Nat.clog 2 n / 2 :=
  hc.balanced_rows (directedHamiltonian_sandwich _) hA

end QGCT.BooleanSemantics
