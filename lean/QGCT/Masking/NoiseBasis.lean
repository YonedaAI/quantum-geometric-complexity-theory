module

public import QGCT.Masking.NoiseDetect

/-!
# Minimal parity detectors

A detector for S has at least |S| elements, since all restricted
parity queries have distinct response vectors. Minimality provides
private separating queries and therefore distinct subset sums.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

namespace Noise

variable {X : Type*} [Fintype X]
    {S : Finset X} {B : Finset (X → Bool)}

omit [Fintype X] in
def rowSum (A : Finset (X → Bool)) : X → Bool :=
  fun x => bit.symm (∑ u ∈ A, bit (u x))

theorem test_xor (u v y : X → Bool) :
    test (fun x => u x ^^ v x) y = test u y * test v y := by
  have he (a b c : Bool) : zs ((a ^^ b) && c) = zs (a && c) * zs (b && c) := by
    cases a <;> cases b <;> cases c <;> decide
  simp only [test,he,prod_mul_distrib]

theorem test_symm (u y : X → Bool) : test u y = test y u := by simp [test,Bool.and_comm]

theorem test_sq (u y : X → Bool) : test u y * test u y = 1 := by
  simp [test,← prod_mul_distrib]

theorem test_rowSum (A : Finset (X → Bool)) (y : X → Bool) :
    test (rowSum A) y = ∏ u ∈ A, test u y := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [rowSum,test]
  | @insert u A hu ih =>
    have he : rowSum (insert u A) = fun x => u x ^^ rowSum A x := by
      funext x
      simp [rowSum,sum_insert hu,bit_add]
    rw [he,test_xor,ih,prod_insert hu]

theorem Detect.card (hd : Detect S B) : #S ≤ #B := by
  classical
  let pad (f : S → Bool) (x : X) := if hx : x ∈ S then f ⟨x,hx⟩ else false
  let obs (f : S → Bool) (u : B) := decide (test (pad f) u.val = 1)
  have hi : Function.Injective obs := by
    intro f g he
    have hh (u) (hu : u ∈ B) : test u (fun x => pad f x ^^ pad g x) = 1 := by
      rw [test_symm,test_xor]
      have ht := congrFun he ⟨u,hu⟩
      simp only [obs,decide_eq_decide] at ht
      have h₁ := test_sq (pad f) u
      have h₂ := test_sq (pad g) u
      have hn (a : ℤ) (ha : a*a = 1) : a = 1 ∨ a = -1 := by
        exact sq_eq_one_iff.mp (by rw [sq,ha])
      rcases hn _ h₁ with hf|hf <;> rcases hn _ h₂ with hg|hg <;>
        simp [hf,hg] at ht ⊢
    funext x
    have hp := hd _ hh x.val x.property
    simpa [pad,x.property] using hp
  have hc := Fintype.card_le_of_injective obs hi
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

theorem Detect.private_test (hd : Detect S B) (hmin : ∀ A ⊆ B, Detect S A → #B ≤ #A)
    (u) (hu : u ∈ B) :
    ∃ y, test u y ≠ 1 ∧ ∀ v ∈ B, v ≠ u → test v y = 1 := by
  have hn : ¬ Detect S (B.erase u) :=
    fun h => (card_erase_lt_of_mem hu).not_ge (hmin _ (erase_subset _ _) h)
  unfold Detect at hn
  push Not at hn
  obtain ⟨y,hy,x,hx,hh⟩ := hn
  refine ⟨y,fun he => hh (hd _ ?_ _ hx),fun v hv hne => hy v (mem_erase.mpr ⟨hne,hv⟩)⟩
  intro v hv
  by_cases h : v = u
  · exact h.symm ▸ he
  exact hy v (mem_erase.mpr ⟨h,hv⟩)

theorem Detect.independent (hd : Detect S B) (hmin : ∀ A ⊆ B, Detect S A → #B ≤ #A) :
    Set.InjOn (rowSum (X := X)) ↑B.powerset := by
  have hh {A C : Finset (X → Bool)} (ha : A ⊆ B) (hc : C ⊆ B) (he : rowSum A = rowSum C) :
      A ⊆ C := by
    intro u hu
    by_contra hn
    obtain ⟨y,hy,hv⟩ := hd.private_test hmin u (ha hu)
    have ht : (∏ a ∈ A, test a y) = ∏ c ∈ C, test c y := by
      rw [← test_rowSum,he,test_rowSum]
    rw [prod_eq_single_of_mem u hu (fun v h hne => hv v (ha h) hne),
      prod_eq_one (fun v h => hv v (hc h) (fun he => hn (he ▸ h)))] at ht
    exact hy ht
  intro A ha C hc he
  exact Subset.antisymm (hh (mem_powerset.mp ha) (mem_powerset.mp hc) he)
    (hh (mem_powerset.mp hc) (mem_powerset.mp ha) he.symm)

theorem Detect.basis (hd : Detect S B) :
    ∃ U ⊆ B, #S ≤ #U ∧ Set.InjOn (rowSum (X := X)) ↑U.powerset := by
  classical
  let T := B.powerset.filter (Detect S)
  have ht : B ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hd⟩
  obtain ⟨U,hu,hm⟩ := exists_min_image T Finset.card ⟨B,ht⟩
  obtain ⟨hsub,hd'⟩ := mem_filter.mp hu
  have hh := mem_powerset.mp hsub
  exact ⟨U,hh,hd'.card,hd'.independent fun A ha he =>
    hm A (mem_filter.mpr ⟨mem_powerset.mpr (ha.trans hh),he⟩)⟩

end Noise

end QGCT.Masking
