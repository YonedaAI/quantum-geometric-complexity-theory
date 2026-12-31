module

public import QGCT.BooleanSemantics.InteractionPolynomial
public import QGCT.Transfer.Prices

/-!
# Interaction degree of whole-pool gate prices

Suppose a singleton costs more than four gates. Pair all other truth tables
except zero with their XOR translates by the target. On every nonempty set of
pairs the target can be added with four gates. A discrete derivative of the
pool price is therefore in `{0,…,4}` except at the origin.

For `M = 2^(2^n) / 2 - 1`, any integer polynomial representing the price has
degree `d` and monomial count `s` satisfying `M + 5 ≤ 5*d` and `2^M ≤ s^5`.
Both conclusions concern representations of the entire price function.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Finset Cslib MvPolynomial
open Cslib.BitString (bitPoint multilinearExtension eval_multilinearExtension
  multilinearExtension_mem_restrictDegree)

variable {n : ℕ} {P : Price n} {f : BooleanFunction n}

theorem price_empty (P : Price n) : P.value ∅ = 0 :=
  Nat.eq_zero_of_le_zero ((P.mono (Set.empty_subset _)).trans P.free.le)

/-- The target cannot be the all-zero function. -/
theorem exists_true_of_price_gt_one (h : 1 < P.value {f}) : ∃ a, f a = true := by
  by_contra hno
  have hf : f = (fun _ => false) := funext fun x =>
    Bool.eq_false_iff.mpr (fun hx => hno ⟨x, hx⟩)
  have hc : P.value (insert (fun _ => false) ∅) ≤ P.value ∅ + 1 :=
    P.step ∅ (.const false) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  rw [price_empty] at hc
  rw [hf] at h
  exact (not_le_of_gt h) (by simpa using hc)

/-- Four legal gate steps give the pointwise XOR of two available functions. -/
theorem price_add_xor_le (P : Price n) {s : Pool n} {g h : BooleanFunction n}
    (hg : g ∈ s) (hh : h ∈ s) :
    P.value (insert (fun x => g x ^^ h x) s) ≤ P.value s + 4 := by
  let u : BooleanFunction n := fun x => g x || h x
  let v : BooleanFunction n := fun x => g x && h x
  let w : BooleanFunction n := fun x => !(v x)
  let s₁ := insert u s
  let s₂ := insert v s₁
  let s₃ := insert w s₂
  have h₁ : P.value s₁ ≤ P.value s + 1 :=
    P.step s .or (fun i => if i.val = 0 then g else h)
      (fun i => by split <;> assumption)
  have h₂ : P.value s₂ ≤ P.value s₁ + 1 :=
    P.step s₁ .and (fun i => if i.val = 0 then g else h)
      (fun i => Set.mem_insert_of_mem _ (by split <;> assumption))
  have h₃ : P.value s₃ ≤ P.value s₂ + 1 :=
    P.step s₂ .not (fun _ => v) (fun _ => Set.mem_insert _ _)
  have h₄ : P.value (insert (fun x => u x && w x) s₃) ≤ P.value s₃ + 1 := by
    have hu : u ∈ s₃ := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hw : w ∈ s₃ := Set.mem_insert _ _
    exact P.step s₃ .and (fun i => if i.val = 0 then u else w)
      (fun i => by split <;> assumption)
  have he : (fun x => g x ^^ h x) = (fun x => u x && w x) := by
    funext x
    unfold u w v
    cases g x <;> cases h x <;> rfl
  rw [he]
  have hsub : s ⊆ s₃ := fun _ hx =>
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx))
  exact (P.mono (Set.insert_subset_insert hsub)).trans (by omega)

/-- One representative from each nontrivial XOR pair. The vertex `a` is
chosen with `f a = true`, so the representatives have value false at `a`. -/
def pairReps (a : BitString n) : Finset (BooleanFunction n) :=
  (univ.filter (fun g : BooleanFunction n => g a = false)).erase (fun _ => false)

theorem card_pairReps (a : BitString n) : (pairReps a).card = 2 ^ (2 ^ n) / 2 - 1 := by
  let B := univ.filter (fun g : BooleanFunction n => g a = false)
  let B' := univ.filter (fun g : BooleanFunction n => ¬ g a = false)
  have he : B.card = B'.card := by
    apply card_bij (fun g _ x => !(g x))
    · intro g hg
      simp [B', (mem_filter.mp hg).2]
    · intro g _ h _ e
      funext x
      simpa using congrArg Bool.not (congrFun e x)
    · intro g hg
      refine ⟨fun x => !(g x), ?_, funext fun x => Bool.not_not _⟩
      simp [B, (mem_filter.mp hg).2]
  have hsum : B.card + B'.card = 2 ^ (2 ^ n) := by
    simpa only [card_univ, BooleanFunction, BitString, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] using card_filter_add_card_filter_not
        (s := univ) (fun g : BooleanFunction n => g a = false)
  have h0 : (fun _ => false) ∈ B := mem_filter.mpr ⟨mem_univ _, rfl⟩
  change (B.erase _).card = _
  rw [card_erase_of_mem h0]
  omega

/-- Two functions differing by `f` have the same label. -/
def pairLabel (a : BitString n) (f g : BooleanFunction n) : BooleanFunction n :=
  if g a then (fun x => g x ^^ f x) else g

theorem price_add_target_le (P : Price n) {a : BitString n} (ha : f a = true)
    {S : Finset (BooleanFunction n)} (hs : S ⊆ pairReps a) (hne : S.Nonempty) :
    P.value (insert f (↑(pullPool f (pairLabel a f) S) : Pool n)) ≤
      P.value (↑(pullPool f (pairLabel a f) S) : Pool n) + 4 := by
  obtain ⟨g, hg⟩ := hne
  obtain ⟨h0, hga⟩ := mem_erase.mp (hs hg)
  have hga := (mem_filter.mp hga).2
  let h : BooleanFunction n := fun x => g x ^^ f x
  have hh : h a = true := by simp [h, hga, ha]
  have he : (fun x => g x ^^ h x) = f := by
    funext x
    unfold h
    cases g x <;> cases f x <;> rfl
  have hgmem : g ∈ (↑(pullPool f (pairLabel a f) S) : Pool n) := by
    refine mem_pullPool.mpr ⟨?_, by simpa [pairLabel, hga] using hg⟩
    intro e
    rw [e, ha] at hga
    contradiction
  have hhmem : h ∈ (↑(pullPool f (pairLabel a f) S) : Pool n) := by
    have hlabel : pairLabel a f h = g := by
      rw [pairLabel, ite_eq_left hh]
      funext x
      unfold h
      cases g x <;> cases f x <;> rfl
    refine mem_pullPool.mpr ⟨?_, by rwa [hlabel]⟩
    intro e
    apply h0
    funext x
    have hx := congrFun e x
    unfold h at hx
    cases hgx : g x <;> cases hfx : f x <;> simp [hgx, hfx] at hx ⊢
  simpa only [he] using price_add_xor_le P hgmem hhmem

/-- The price represented as a polynomial of membership indicators. -/
def poolPolynomial (P : Price n) : MvPolynomial (BooleanFunction n) ℤ :=
  multilinearExtension (fun x => (P.value {g | x g = true} : ℤ))

theorem poolPolynomial_multilinear (P : Price n) :
    poolPolynomial P ∈ restrictDegree _ ℤ 1 :=
  multilinearExtension_mem_restrictDegree _

theorem eval_poolPolynomial (P : Price n) (S : Finset (BooleanFunction n)) :
    eval (bitPoint (bits S)) (poolPolynomial P) = (P.value S : ℤ) := by
  rw [poolPolynomial, eval_multilinearExtension]
  simp [bits]

/-- The high-degree monomial can be chosen to involve the target itself.
Even counting only monomials containing that variable gives the lower bound.
The representation need not be multilinear. -/
theorem interaction_terms {p : MvPolynomial (BooleanFunction n) ℤ}
    (hp : ∀ S : Finset (BooleanFunction n), eval (bitPoint (bits S)) p = (P.value S : ℤ))
    (hf : 4 < P.value {f}) :
    (∃ e ∈ p.support, f ∈ e.support ∧
      2 ^ (2 ^ n) / 2 - 1 + 5 ≤ 5 * e.support.card) ∧
    2 ^ (2 ^ (2 ^ n) / 2 - 1) ≤ #{e ∈ p.support | f ∈ e.support} ^ 5 := by
  obtain ⟨a, ha⟩ := exists_true_of_price_gt_one (P := P) (f := f) (by omega)
  let q := pullDifference p f (pairLabel a f)
  have hq (S : Finset (BooleanFunction n)) :
      eval (bitPoint (bits S)) q =
        (P.value (insert f (↑(pullPool f (pairLabel a f) S) : Pool n)) : ℤ) -
        (P.value (↑(pullPool f (pairLabel a f) S) : Pool n) : ℤ) := by
    unfold q
    rw [eval_pullDifference, hp, hp, coe_insert]
  have hz : (5 : ℤ) ≤ eval (bitPoint (bits ∅)) q := by
    rw [hq, pullPool_empty, coe_empty, price_empty]
    simp
    omega
  have hs (S : Finset (BooleanFunction n)) (hS : S ⊆ pairReps a) (hne : S.Nonempty) :
      0 ≤ eval (bitPoint (bits S)) q ∧ eval (bitPoint (bits S)) q < (5 : ℤ) := by
    rw [hq]
    have h₁ := price_add_target_le P ha hS hne
    have h₂ := P.mono (Set.subset_insert f (↑(pullPool f (pairLabel a f) S) : Pool n))
    omega
  obtain ⟨hd, hc⟩ := small_range_bounds (A := pairReps a) (p := q) (r := 5)
    (by decide) (by simpa using hz) (by simpa using hs)
  rw [card_pairReps] at hd hc
  have hcount := hc.trans (Nat.pow_le_pow_left
    (pullDifference_support_le_filter p f (pairLabel a f)) 5)
  refine ⟨?_, hcount⟩
  let T := {e ∈ p.support | f ∈ e.support}
  have hT : T.Nonempty := by
    by_contra hno
    change _ ≤ T.card ^ 5 at hcount
    rw [not_nonempty_iff_eq_empty.mp hno, card_empty] at hcount
    exact (Nat.pow_pos (by decide : 0 < 2) (n := 2 ^ (2 ^ n) / 2 - 1)).not_ge hcount
  obtain ⟨e, he, hmax⟩ := exists_max_image T (fun e => e.support.card) hT
  obtain ⟨hep, hef⟩ := mem_filter.mp he
  have hbound : q.totalDegree ≤ e.support.card - 1 := by
    apply totalDegree_finsetSum_le
    intro b hb
    apply (isHomogeneous_monomial _ (degree_squarefreeExp _)).totalDegree_le.trans
    apply card_image_le.trans
    rw [card_erase_of_mem (mem_filter.mp hb).2]
    exact Nat.sub_le_sub_right (hmax _ hb) 1
  have hpos := card_pos.mpr (show e.support.Nonempty from ⟨f, hef⟩)
  exact ⟨e, hep, hef, by omega⟩

/-- Interaction degree and sparsity of every polynomial giving the exact
pool price. Subtracting the five test constants adds no new monomial. -/
theorem interaction_bounds_of_represents {p : MvPolynomial (BooleanFunction n) ℤ}
    (hp : ∀ S : Finset (BooleanFunction n), eval (bitPoint (bits S)) p = (P.value S : ℤ))
    (hf : 4 < P.value {f}) :
    2 ^ (2 ^ n) / 2 - 1 + 5 ≤ 5 * p.totalDegree ∧
    2 ^ (2 ^ (2 ^ n) / 2 - 1) ≤ p.support.card ^ 5 := by
  obtain ⟨⟨e, he, _, hd⟩, hs⟩ := interaction_terms hp hf
  exact ⟨hd.trans (Nat.mul_le_mul_left _ ((support_card_le_degree e).trans (le_totalDegree he))),
    hs.trans (Nat.pow_le_pow_left (card_filter_le _ _) _)⟩

/-- The canonical multilinear polynomial of any successful singleton price
already has enormous interaction degree and support. -/
theorem interaction_bounds (hf : 4 < P.value {f}) :
    2 ^ (2 ^ n) / 2 - 1 + 5 ≤ 5 * (poolPolynomial P).totalDegree ∧
    2 ^ (2 ^ (2 ^ n) / 2 - 1) ≤ (poolPolynomial P).support.card ^ 5 :=
  interaction_bounds_of_represents (eval_poolPolynomial P) hf

end QGCT.BooleanSemantics
