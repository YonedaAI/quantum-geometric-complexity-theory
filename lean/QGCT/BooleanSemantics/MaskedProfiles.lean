module

public import QGCT.BooleanSemantics.BalancedPhase
public import QGCT.BooleanSemantics.MaskedFunctions
public import QGCT.Transfer.Prices

/-!
# Exponential separation with matched joint profiles on input slices

For any number `d` of named input coordinates, prepend `d+1` parity bits.
At least one parity bit is unnamed. Toggling that bit as a function of the
original inputs intertwines any two masked truth tables while fixing every
named coordinate. The same change of basis therefore works for every
phase slot using that slice and the output.

The pair of functions works for all slices at once. The intertwining
permutation is allowed to depend on the slice.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Finset Cslib Cslib.Circuits
open Cslib.Circuits.Boolean (interpretation)

variable {n m r d : ℕ}

/-- Relabel only the tail of a bit string. -/
def permuteTail (e : Equiv.Perm (BitString n)) (x : BitString (n + 1)) : BitString (n + 1) :=
  Fin.cons (x 0) (e (Fin.tail x))

theorem permuteTail_involutive {e : Equiv.Perm (BitString n)} (he : Function.Involutive e) :
    Function.Involutive (permuteTail e) := by
  intro x
  unfold permuteTail
  rw [Fin.cons_zero, Fin.tail_cons, he, Fin.cons_self_tail]

/-- Any one mask coordinate suffices to transport the entire truth table.
Every other bit is fixed literally. -/
theorem maskParity_intertwine (f g : BooleanFunction n) (i : Fin (n + r)) (hi : i.val < r) :
    ∃ e : Equiv.Perm (BitString (n + r)), Function.Involutive e ∧
      maskParity f r ∘ e = maskParity g r ∧
      ∀ x j, j ≠ i → e x j = x j := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases i using Fin.cases with
    | zero =>
      let h : BooleanFunction (n + r) := fun x => maskParity f r x ^^ maskParity g r x
      refine ⟨rowInvolution h, toggleFirst_involutive h, ?_, ?_⟩
      · funext x
        change balancedLift (maskParity f r) (Fin.cons (balancedLift h x) (Fin.tail x)) =
          balancedLift (maskParity g r) x
        rw [balancedLift_cons]
        unfold balancedLift h
        cases x 0 <;> cases maskParity f r (Fin.tail x) <;>
          cases maskParity g r (Fin.tail x) <;> rfl
      · intro x j hj
        cases j using Fin.cases with
        | zero => contradiction
        | succ j => rfl
    | succ i =>
      obtain ⟨e, he, heq, hfix⟩ := ih i (Nat.lt_of_succ_lt_succ hi)
      refine ⟨Function.Involutive.toPerm _ (permuteTail_involutive he),
        permuteTail_involutive he, ?_, ?_⟩
      · funext x
        change balancedLift (maskParity f r) (permuteTail e x) = balancedLift (maskParity g r) x
        rw [permuteTail, balancedLift_cons]
        exact congrArg (fun b => x 0 ^^ b) (congrFun heq (Fin.tail x))
      · intro x j hj
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
          exact hfix (Fin.tail x) j (fun h => hj (congrArg Fin.succ h))

/-- The bits visible to a set of named coordinates. -/
def visible (S : Finset (Fin m)) (x : BitString m) : ↥S → Bool := fun i => x i

/-- The two functions are intertwined by an involution preserving the
entire input slice, not merely its cardinality. -/
def SameSlices (S : Finset (Fin m)) (g h : BooleanFunction m) : Prop :=
  ∃ e : Equiv.Perm (BitString m), Function.Involutive e ∧ g ∘ e = h ∧
    visible S ∘ e = visible S

theorem maskParity_sameSlices (f g : BooleanFunction n)
    {S : Finset (Fin (n + r))} (hs : S.card < r) :
    SameSlices S (maskParity f r) (maskParity g r) := by
  let emb (i : Fin r) : Fin (n + r) := ⟨i.val, by omega⟩
  have hinj : Function.Injective emb := fun _ _ h => Fin.ext (congrArg (fun k : Fin (n + r) => k.val) h)
  have hcard : (univ.image emb).card = r := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  obtain ⟨k, hk, hks⟩ := exists_mem_notMem_of_card_lt_card (hs.trans_eq hcard.symm)
  obtain ⟨i, _, rfl⟩ := mem_image.mp hk
  obtain ⟨e, he, heq, hfix⟩ := maskParity_intertwine f g (emb i) i.isLt
  refine ⟨e, he, heq, ?_⟩
  funext x j
  exact hfix x j (fun h => hks (h ▸ j.property))

variable {S : Finset (Fin m)} {g h : BooleanFunction m}

/-- Counts agree for any predicate on the named bits and the output. -/
theorem SameSlices.count (he : SameSlices S g h) (test : (↥S → Bool) → Bool → Bool) :
    Phase.count (fun x => test (visible S x) (g x)) =
      Phase.count (fun x => test (visible S x) (h x)) := by
  obtain ⟨e, _, heq, hv⟩ := he
  symm
  have ht (x) : test (visible S (e x)) (g (e x)) = test (visible S x) (h x) :=
    congrArg₂ test (congrFun hv x) (congrFun heq x)
  unfold Phase.count Quantum.accepting
  apply card_bij (fun x _ => e x)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (ht x).trans (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ h => e.injective h
  · intro x hx
    obtain ⟨y, rfl⟩ := e.surjective x
    exact ⟨y, mem_filter.mpr ⟨mem_univ _, (ht y).symm.trans (mem_filter.mp hx).2⟩, rfl⟩

theorem SameSlices.phaseData (he : SameSlices S g h) (test : (↥S → Bool) → Bool → Bool) :
    SamePhaseData (fun x => test (visible S x) (g x))
      (fun x => test (visible S x) (h x)) :=
  samePhaseData_of_count (he.count test)

/-- Arbitrarily many slots may inspect the same slice and output. -/
theorem SameSlices.conjugacyInvariant {ι T : Type*} (he : SameSlices S g h)
    {D : (ι → Matrix (BitString m) (BitString m) ℂ) → T} (hD : ConjugacyInvariant D)
    (test : ι → (↥S → Bool) → Bool → Bool) :
    D (phaseSlots (visible S) test g) = D (phaseSlots (visible S) test h) := by
  obtain ⟨e, _, heq, hv⟩ := he
  exact hD.eq_of_relabeling e heq hv test

/-- On every slice with fewer visible bits than mask bits, the output is
still perfectly balanced. -/
theorem maskParity_slice_balanced (f : BooleanFunction n) {S : Finset (Fin (n + r))}
    (hs : S.card < r) (a : ↥S → Bool) :
    #{x | visible S x = a ∧ maskParity f r x = false} =
      #{x | visible S x = a ∧ maskParity f r x = true} := by
  have hcompl (k : ℕ) : maskParity (fun x => !(f x)) k = fun x => !(maskParity f k x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [maskParity_step, ih]
      funext x
      change (x 0 ^^ !(maskParity f k (Fin.tail x))) = !(x 0 ^^ maskParity f k (Fin.tail x))
      cases x 0 <;> cases maskParity f k (Fin.tail x) <;> rfl
  have h := (maskParity_sameSlices (fun x => !(f x)) f hs).count
    (fun y b => decide (y = a ∧ b = true))
  rw [hcompl] at h
  simpa [Phase.count, Quantum.accepting] using h

/-- Dependence only on the individual profiles for all slices of size
at most `d`. The relabelings may vary between slices. -/
def SlicePrice (P : Price m) (d : ℕ) : Prop :=
  ∀ g h : BooleanFunction m,
    (∀ S, S.card ≤ d → SameSlices S g h) → P.value {g} = P.value {h}

theorem SlicePrice.maskParity_le {P : Price (n + (d + 1))} (hP : SlicePrice P d)
    (f : BooleanFunction n) : P.value {maskParity f (d + 1)} ≤ 4 * d := by
  let g : BooleanFunction n := fun _ => false
  have he := hP (maskParity f (d + 1)) (maskParity g (d + 1))
    (fun _ hs => maskParity_sameSlices _ _ (Nat.lt_succ_of_le hs))
  rw [he]
  exact (P.circuit_bound _).trans (easy_mask_complexity n d)

/-- A single base function works simultaneously for every number of named
coordinates. The comparison function is parity on the added bits alone. -/
theorem exists_indistinguishable_masks (hn : 6 ≤ n) :
    ∃ f : BooleanFunction n, ∀ d : ℕ,
      let g := maskParity (fun _ : BitString n => false) (d + 1)
      let h := maskParity f (d + 1)
      IsBalancedTable g ∧ IsBalancedTable h ∧
      (∀ S, S.card ≤ d → SameSlices S g h) ∧
      complexity interpretation (single g) ≤ 4 * d ∧
      2 ^ n / (4 * n) ≤ complexity interpretation (single h) := by
  obtain ⟨f, hf⟩ := exists_hard_all_masks hn
  exact ⟨f, fun d => ⟨maskParity_balanced _ _, maskParity_balanced _ _,
    fun _ hs => maskParity_sameSlices _ _ (Nat.lt_succ_of_le hs),
    easy_mask_complexity n d, hf _⟩⟩

end QGCT.BooleanSemantics
