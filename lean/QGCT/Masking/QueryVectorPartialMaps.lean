module

public import QGCT.Masking.QueryVectorPacked

/-!
# Uniformly coding the partial matching on constant tensor rows
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

open QGCT.Langlands.Arithmetic

variable {I : Type*} {N : ℕ}

/-- All labels returned on diagonal inputs, grouped according to the
input coordinate whose value they would have to match on a diagonal output. -/
abbrev RowCode (n k : ℕ) := Dictionary n k × (Fin n → Fin (n+k) → Bool)

def RowCode.matches (C : RowCode n k) (x y : BitString n) :=
  ∀ j l, C.2 j l = true → C.1.val x l = y j

def RowCode.push (C : RowCode n k) (x : BitString n) :=
  if h : ∃ y, RowCode.matches C x y then Classical.choose h else origin n

def RowCode.pull (C : RowCode n k) (y : BitString n) :=
  if h : ∃ x, RowCode.matches C x y then Classical.choose h else origin n

theorem rowCode_count (n k : ℕ) :
    Fintype.card (RowCode n k) ≤ 2^(charges n k + (n+k)*n) := by
  simp only [RowCode,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    pow_add,pow_mul]
  exact Nat.mul_le_mul_right _ (dictionary_count n k)

/-- This estimate uses only the number of distinct coordinate functions,
even for arbitrarily many tensor slots. -/
theorem diagonal_price (a b : I × Fin n ≃ Fin N)
    (π : Equiv.Perm (I → BitString n)) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation a b π)) ≤ k) :
    Mode.prices.cost (coordinates
      (fun x : BitString n => fun j => π (fun _ => x) (b.symm j).1 (b.symm j).2)) ≤ k := by
  let φ : BitString n → BitString N := fun x j => x (a.symm j).2
  let F := packedPermutation a b π
  have hf : poolCost (coordinates φ) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply le_trans _ (optimalPrice n).free.le
    apply (optimalPrice n).mono
    rintro _ ⟨j,rfl⟩
    exact ⟨(a.symm j).2,rfl⟩
  have hh := maximum_substitution φ (coordinates F)
  rw [coords_comp] at hh
  have he : F ∘ φ = fun x : BitString n => fun j =>
      π (fun _ => x) (b.symm j).1 (b.symm j).2 := by
    funext x j
    simp [F,φ,packedPermutation]
  rw [← he]
  apply Nat.ceil_le.mpr
  exact hh.trans ((add_le_add_left (maximum_cost _) _).trans
    (by rw [hf,Nat.cast_zero,zero_add];exact (q.price_le _).trans (Nat.cast_le.mpr hc)))

def Captures (C : RowCode n k) (π : Equiv.Perm (I → BitString n)) :=
  ∀ x y, RowCode.matches C x y ↔ π (fun _ => x) = fun _ => y

theorem capture (hn : 0<n) (a b : I × Fin n ≃ Fin N)
    (π : Equiv.Perm (I → BitString n)) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation a b π)) ≤ k) :
    ∃ C : RowCode n k, Captures C π := by
  obtain ⟨Y,hY⟩ := dictionary hn Mode.prices _ (diagonal_price a b π q hc)
  have ht (i : I) (j : Fin n) :
      ∃ l, ∀ x : BitString n, Y.val x l = π (fun _ => x) i j := by
    obtain ⟨l,hl⟩ := hY (show (fun x : BitString n => π (fun _ => x) i j) ∈ _
      from ⟨b (i,j),by simp⟩)
    exact ⟨l,fun x => congrFun hl x⟩
  choose f hf using ht
  let E := fun j l => decide (∃ i, f i j = l)
  refine ⟨(Y,E),fun x y => ?_⟩
  constructor
  · intro h
    funext i j
    exact (hf i j x).symm.trans (h j (f i j) (decide_eq_true ⟨i,rfl⟩))
  intro h j l hl
  obtain ⟨i,rfl⟩ := of_decide_eq_true (show decide (∃ i, f i j = l) = true from hl)
  exact (hf i j x).trans (congrFun (congrFun h i) j)

theorem Captures.evaluate {C : RowCode n k} {π : Equiv.Perm (I → BitString n)}
    (hC : Captures C π) (i : I) {x y : BitString n}
    (he : π (fun _ => x) = fun _ => y) : RowCode.push C x = y ∧ RowCode.pull C y = x := by
  have hm := (hC x y).mpr he
  have he₁ : ∃ y, RowCode.matches C x y := ⟨y,hm⟩
  have he₂ : ∃ x, RowCode.matches C x y := ⟨x,hm⟩
  rw [RowCode.push,dite_eq_left he₁,RowCode.pull,dite_eq_left he₂]
  exact ⟨congrFun (((hC x _).mp (Classical.choose_spec he₁)).symm.trans he) i,
    congrFun (π.injective (((hC _ y).mp (Classical.choose_spec he₂)).trans he.symm)) i⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
