module

public import QGCT.Gap.ProfilePolynomial

/-!
# Exact two-row profiles and monotonicity

With constants present, a two-row closure consists of all Boolean
functions monotone for the preorder induced by the pool. Starting
from any monotone integer rank, negate successive high-to-low binary
digits. One paid gate per digit suffices to make that rank constant
on every remaining comparable pair.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b k : ℕ} {S T : Pool n} {f : BooleanFunction n} {p : Pool n → ℕ}
  {x y : BitString n}

def precedes (S : Pool n) (x y : BitString n) : Prop :=
  ∀ g ∈ S, g x = true → g y = true

theorem precedes.restrict (h : precedes T x y) (hs : S ⊆ T) : precedes S x y :=
  fun g hg => h g (hs hg)

theorem precedes.le (h : precedes S x y) (hs : inputs n ⊆ S) : x ≤ y :=
  fun i => Bool.le_iff_imp.mpr (h _ (hs ⟨i,rfl⟩))

theorem precedes.hull (h : precedes S x y) : precedes (Slices.hull 2 S) x y := by
  intro f hf hx
  let z : Fin 2 → BitString n := ![x,y]
  obtain ⟨g,hg,he⟩ := mem_hull.mp hf z
  have he₀ : g x = f x := congrFun he 0
  have he₁ : g y = f y := congrFun he 1
  exact he₁.symm.trans (h g hg (he₀.trans hx))

theorem hull_two (hc : HasConstants S) :
    f ∈ hull 2 S ↔ ∀ x y, precedes S x y → f x = true → f y = true := by
  refine ⟨fun h x y hr => hr.hull f h,?_⟩
  intro hf z
  have hi (x y : BitString n) (hx : f x = true) (hy : f y = false) :
      ∃ g ∈ S, g x = true ∧ g y = false := by
    by_contra! h
    have hu : precedes S x y := fun g hg hx => Bool.eq_true_of_not_eq_false (h g hg hx)
    exact Bool.false_ne_true (hy.symm.trans (hf x y hu hx))
  cases hx : f (z 0) <;> cases hy : f (z 1)
  · refine ⟨_,hc false,funext fun i => ?_⟩
    fin_cases i
    · exact hx.symm
    · exact hy.symm
  · obtain ⟨g,hg,h₁,h₀⟩ := hi _ _ hy hx
    refine ⟨g,hg,funext fun i => ?_⟩
    fin_cases i
    · exact h₀.trans hx.symm
    · exact h₁.trans hy.symm
  · obtain ⟨g,hg,h₀,h₁⟩ := hi _ _ hx hy
    refine ⟨g,hg,funext fun i => ?_⟩
    fin_cases i
    · exact h₀.trans hx.symm
    · exact h₁.trans hy.symm
  refine ⟨_,hc true,funext fun i => ?_⟩
  fin_cases i
  · exact hx.symm
  · exact hy.symm

theorem binary_reduce (hp : GateBudget p b) (hi : ProfileInvariant 2 p)
    (r : BitString n → ℕ) (hc : HasConstants S)
    (hr : ∀ x y, precedes S x y → r x ≤ r y)
    (he : ∀ x y, precedes S x y → r x / 2^k = r y / 2^k) :
    ∃ T, S ⊆ T ∧ p T ≤ p S + k*b ∧ ∀ x y, precedes T x y → r x = r y := by
  induction k generalizing S with
  | zero => exact ⟨S,Set.Subset.rfl,by simp,by simpa using he⟩
  | succ k ih =>
    let g : BooleanFunction n := fun x => decide (r x / 2^k % 2 = 1)
    have digit (x y) (h : precedes S x y) :
        r x / 2^k / 2 = r y / 2^k / 2 := by
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← pow_succ]
      exact he x y h
    have hg : g ∈ hull 2 S := by
      apply (hull_two hc).mpr
      intro x y h
      simp only [g,decide_eq_true_eq]
      have hl := Nat.div_le_div_right (c := 2^k) (hr _ _ h)
      have hu := digit _ _ h
      omega
    let T := insert (fun x => !(g x)) (hull 2 S)
    have hs : S ⊆ T := (hull_extensive _ _).trans (Set.subset_insert _ _)
    have hu : p T ≤ p S + b := by
      rw [← hi.hull_eq S]
      exact hp.step _ .not (fun _ => g) (fun _ => hg)
    have hl (x y) (h : precedes T x y) : r x / 2^k = r y / 2^k := by
      have hf := h g (Set.mem_insert_of_mem _ hg)
      have hn := h (fun x => !(g x)) (Set.mem_insert _ _)
      simp only [g, Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not] at hf hn
      have hh := digit _ _ (h.restrict hs)
      omega
    obtain ⟨U,ht,hv,hw⟩ := ih (hc.mono hs) (fun x y h => hr x y (h.restrict hs)) hl
    exact ⟨U,hs.trans ht,by rw [Nat.succ_mul]; omega,hw⟩

theorem two_row_relative (hp : GateBudget p b) (hi : ProfileInvariant 2 p)
    (hs : inputs n ⊆ S) (hc : HasConstants S)
    (r : BitString n → ℕ) (hr : Monotone r) (hk : ∀ x, r x < 2^k)
    (hT : ∀ f ∈ T, ∀ x y, x ≤ y → r x = r y → f x = true → f y = true) :
    p T ≤ p S+k*b := by
  obtain ⟨U,ht,hv,he⟩ := binary_reduce hp hi r hc
    (fun _ _ h => hr (h.le hs)) (k := k) (fun x y _ => by
      rw [Nat.div_eq_of_lt (hk x),Nat.div_eq_of_lt (hk y)])
  have hw : T ⊆ hull 2 U := by
    intro f hf
    exact (hull_two (hc.mono ht)).mpr fun x y h => hT f hf x y
      (h.le (hs.trans ht)) (he x y h)
  have hh := hp.mono hw
  rw [hi.hull_eq] at hh
  exact hh.trans hv

theorem two_row_upper (hp : GateBudget p b) (hi : ProfileInvariant 2 p)
    (r : BitString n → ℕ) (hr : Monotone r) (hk : ∀ x, r x < 2^k)
    (hT : ∀ f ∈ T, ∀ x y, x ≤ y → r x = r y → f x = true → f y = true) :
    p T ≤ (k+2)*b := by
  obtain ⟨S,hs,hc,hu⟩ := hp.constants
  have hh := two_row_relative hp hi hs hc r hr hk hT
  rw [Nat.add_mul]
  omega

end QGCT.Gap.Slices
