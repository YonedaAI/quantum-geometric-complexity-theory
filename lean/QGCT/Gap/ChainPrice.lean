module

public import QGCT.Gap.DyadicCharge
public import CslibFrontier.Computability.Circuit.Boolean.Inversion.Markov

/-!
# A submodular price on each ascending input chain

The raw count records the edges of the chain on which at least one
available wire drops. This is a coverage function. Compose with the
concave dyadic charge to obtain a two-row-invariant price which is
free on all monotone functions and charges at most one unit for NOT.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {S T : Pool n} {f : BooleanFunction n}
  {x y : BitString n} {xs : List (BitString n)}

def panel (S : Pool n) (x : BitString n) : ↥S → Bool := fun f => f.val x

theorem panel_le : panel S x ≤ panel S y ↔ precedes S x y := by
  constructor
  · intro h f hf
    exact Bool.le_iff_imp.mp (h ⟨f,hf⟩)
  intro h f
  exact Bool.le_iff_imp.mpr (h _ f.property)

def drops (xs : List (BitString n)) (S : Pool n) := chainDecrease (panel S) xs

@[simp] theorem drops_nil (S : Pool n) : drops [] S = 0 := by simp [drops,chainDecrease]

@[simp] theorem drops_one (x : BitString n) (S : Pool n) : drops [x] S = 0 := by
  simp [drops,chainDecrease]

theorem drops_cons (x y : BitString n) (xs : List (BitString n)) (S : Pool n) :
    drops (x :: y :: xs) S =
      (if precedes S x y then 0 else 1) + drops (y :: xs) S := by
  simp only [drops,chainDecrease,panel_le]

theorem drops_comparison (xs : List (BitString n))
    (h : ∀ x y, precedes T x y → precedes S x y) : drops xs S ≤ drops xs T := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [drops_cons,drops_cons]
      apply Nat.add_le_add _ ih
      specialize h x y
      split_ifs <;> first | decide | tauto

theorem drops_mono (xs : List (BitString n)) : Monotone (drops xs) :=
  fun _ _ h => drops_comparison xs fun _ _ hu => hu.restrict h

theorem drops_hull (xs : List (BitString n)) (S : Pool n) :
    drops xs (hull 2 S) = drops xs S := by
  exact le_antisymm (drops_comparison xs (fun _ _ hu => hu.hull))
    (drops_mono xs (hull_extensive 2 _))

theorem prec_union : precedes (S ∪ T) x y ↔ precedes S x y ∧ precedes T x y :=
  ⟨fun h => ⟨h.restrict Set.subset_union_left,h.restrict Set.subset_union_right⟩,
    fun h g hg => hg.elim (h.1 g) (h.2 g)⟩

theorem drops_square (xs : List (BitString n)) (S T : Pool n) :
    drops xs (S ∪ T) + drops xs (S ∩ T) ≤ drops xs S + drops xs T := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hs (h : precedes S x y) : precedes (S ∩ T) x y := h.restrict Set.inter_subset_left
      have ht (h : precedes T x y) : precedes (S ∩ T) x y := h.restrict Set.inter_subset_right
      simp only [drops_cons x y,prec_union]
      by_cases ha : precedes S x y
      · simp only [ha,hs ha,ite_true,true_and]
        omega
      by_cases hb : precedes T x y
      · simp only [ha,hb,ht hb,ite_true,ite_false,false_and]
        omega
      simp only [ha,hb,ite_false,false_and]
      split <;> omega

theorem drops_free (h : xs.IsChain (· ≤ ·)) (hm : ∀ f ∈ S, Monotone f) :
    drops xs S = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      obtain ⟨hxy,ht⟩ := List.isChain_cons_cons.mp h
      have hu : precedes S x y := fun f hf => Bool.le_iff_imp.mp (hm f hf hxy)
      rw [drops_cons,ite_eq_left hu,ih ht,zero_add]

theorem drops_insert (xs : List (BitString n)) (S : Pool n) (f : BooleanFunction n) :
    drops xs (insert f S) ≤ drops xs S + chainDecrease f xs := by
  induction xs with
  | nil => simp [chainDecrease]
  | cons x xs ih =>
    cases xs with
    | nil => simp [chainDecrease]
    | cons y ys =>
      have hu (h : precedes S x y) (he : f x ≤ f y) : precedes (insert f S) x y := by
        rintro g (rfl | hg)
        · exact Bool.le_iff_imp.mp he
        exact h g hg
      rw [drops_cons,drops_cons,chainDecrease]
      split_ifs <;> first | omega | tauto

theorem drops_single (xs : List (BitString n)) (hf : f ∈ S) :
    chainDecrease f xs ≤ drops xs S := by
  induction xs with
  | nil => simp [chainDecrease]
  | cons x xs ih =>
    cases xs with
    | nil => simp [chainDecrease]
    | cons y ys =>
      have hu (h : precedes S x y) : f x ≤ f y := Bool.le_iff_imp.mpr (h f hf)
      rw [drops_cons,chainDecrease]
      split_ifs <;> first | omega | tauto

theorem decreases_complement (xs : List (BitString n)) (f : BooleanFunction n) :
    chainDecrease (fun x => !(f x)) xs ≤ chainDecrease f xs + 1 := by
  have aux (x : BitString n) (ys : List (BitString n)) :
      chainDecrease (fun x => !(f x)) (x :: ys) + (if f x then 1 else 0) ≤
        chainDecrease f (x :: ys) + 1 := by
    induction ys generalizing x with
    | nil => simp [chainDecrease]; split <;> decide
    | cons y ys ih =>
      specialize ih y
      rw [chainDecrease,chainDecrease]
      cases hx : f x <;> cases hy : f y <;> simp [hy,Bool.le_iff_imp] at ih ⊢ <;> omega
  cases xs with
  | nil => simp [chainDecrease]
  | cons x ys => exact (Nat.le_add_right _ _).trans (aux x ys)

theorem drops_step (xs : List (BitString n)) (S : Pool n)
    (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    drops xs (insert (applyGate o v) S) ≤ 2 * drops xs S + 1 := by
  cases o with
  | not =>
    have hh := drops_insert xs S (fun x => !((v 0) x))
    have hu := decreases_complement xs (v 0)
    have he := drops_single xs (hv 0)
    exact hh.trans (by omega)
  | const b =>
    apply le_trans _ (show drops xs S ≤ 2*drops xs S+1 by omega)
    apply drops_comparison
    rintro x y h g (rfl | hg)
    · exact id
    exact h g hg
  | and =>
    apply le_trans _ (show drops xs S ≤ 2*drops xs S+1 by omega)
    apply drops_comparison
    rintro x y h g (rfl | hg)
    · change (v 0 x && v 1 x) = true → (v 0 y && v 1 y) = true
      simp only [Bool.and_eq_true]
      exact fun hxy => ⟨h _ (hv 0) hxy.1,h _ (hv 1) hxy.2⟩
    exact h g hg
  | or =>
    apply le_trans _ (show drops xs S ≤ 2*drops xs S+1 by omega)
    apply drops_comparison
    rintro x y h g (rfl | hg)
    · change (v 0 x || v 1 x) = true → (v 0 y || v 1 y) = true
      simp only [Bool.or_eq_true]
      exact Or.imp (h _ (hv 0)) (h _ (hv 1))
    exact h g hg

theorem drops_le (h : xs.IsChain (· ≤ ·)) (S : Pool n) : drops xs S ≤ n :=
  (chainDecrease_le_decrease (panel S) h).trans (decrease_le_numInputs _)

def chainBits (n : ℕ) := Nat.log 2 (n+1)

def chainBudget (n : ℕ) := 2 ^ chainBits n

theorem chainBudget_pos (n : ℕ) : 0 < chainBudget n := Nat.two_pow_pos _

theorem chainBudget_le (n : ℕ) : chainBudget n ≤ n+1 :=
  Nat.pow_log_le_self 2 (by omega)

theorem drops_lt (h : xs.IsChain (· ≤ ·)) (S : Pool n) :
    drops xs S < 2^(chainBits n+1) :=
  (drops_le h S).trans_lt ((Nat.lt_succ_self n).trans
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _))

def chainPrice (h : xs.IsChain (· ≤ ·)) : SubmodPrice n (chainBudget n) where
  value S := charge (chainBits n) (drops xs S)
  mono := (charge_strict _).monotone.comp (drops_mono xs)
  free := by
    rw [drops_free h,charge_zero]
    rintro _ ⟨i,rfl⟩ _ _ he
    exact he i
  submod S T := charge_square _ (drops_mono xs Set.inter_subset_left)
    (drops_mono xs Set.subset_union_left) (drops_square xs S T)
  step S o v hv := charge_step (drops_lt h _) (drops_step xs S o v hv)

theorem chainPrice_invariant (h : xs.IsChain (· ≤ ·)) : ProfileInvariant 2 (chainPrice h).value := by
  intro S T hs
  change charge (chainBits n) (drops xs S) = charge (chainBits n) (drops xs T)
  rw [← drops_hull xs S,profile_eq_iff.mp hs,drops_hull]

end QGCT.Gap.Slices
