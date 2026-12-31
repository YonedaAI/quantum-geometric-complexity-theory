module

public import QGCT.Gap.RankCuts

/-!
# Self-dual systems and complement-symmetric descent ranks

On a self-dual pool the two-row closure consists of the self-dual
functions monotone for the induced preorder. A descent rank bounded
by H can be reflected and averaged to have complementary values
summing to H, without increasing its maximum.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n H : ℕ} {S : Pool n} {x y : BitString n} {f : BooleanFunction n}
  {r : BitString n → ℕ}

def mirror (x : BitString n) : BitString n := fun i => !(x i)

@[simp] theorem mirror_mirror (x : BitString n) : mirror (mirror x) = x := by
  funext i
  simp [mirror]

theorem mirror_le (h : x ≤ y) : mirror y ≤ mirror x := by
  intro i
  have hi := Bool.le_iff_imp.mp (h i)
  simp only [mirror,Bool.le_iff_imp,Bool.not_eq_true']
  exact fun he => Bool.eq_false_iff.mpr fun ht => Bool.false_ne_true (he.symm.trans (hi ht))

def SelfDual (f : BooleanFunction n) : Prop := ∀ x, f (mirror x) = !(f x)

def DualPool (S : Pool n) : Prop := ∀ f ∈ S, SelfDual f

theorem DualPool.subset {T : Pool n} (h : DualPool S) (ht : T ⊆ S) : DualPool T :=
  fun _ hf => h _ (ht hf)

theorem dual_inputs (n : ℕ) : DualPool (inputs n) := by
  rintro _ ⟨i,rfl⟩ x
  rfl

theorem SelfDual.neg (h : SelfDual f) : SelfDual (fun x => !(f x)) :=
  fun x => congrArg Bool.not (h x)

theorem DualPool.hull (h : DualPool S) : DualPool (Slices.hull 2 S) := by
  intro f hf x
  obtain ⟨g,hg,he⟩ := mem_hull.mp hf ![x,mirror x]
  have h₁ : g x = f x := congrFun he 0
  have h₂ : g (mirror x) = f (mirror x) := congrFun he 1
  rw [← h₁,← h₂,h _ hg]

theorem dual_hull (h : DualPool S) :
    f ∈ hull 2 S ↔ SelfDual f ∧ ∀ x y, precedes S x y → f x = true → f y = true := by
  refine ⟨fun hf => ⟨h.hull _ hf,fun _ _ he => he.hull _ hf⟩,?_⟩
  rintro ⟨hf,hm⟩ z
  have sep (x y : BitString n) (hx : f x = true) (hy : f y = false) :
      ∃ g ∈ S, g x = true ∧ g y = false := by
    by_contra! hh
    have hp : precedes S x y := fun g hg he => Bool.eq_true_of_not_eq_false (hh g hg he)
    exact Bool.false_ne_true (hy.symm.trans (hm x y hp hx))
  cases hx : f (z 0) <;> cases hy : f (z 1)
  · obtain ⟨g,hg,he,hu⟩ := sep (mirror (z 0)) (z 1) (by rw [hf,hx]; rfl) hy
    rw [h _ hg,Bool.not_eq_true'] at he
    refine ⟨g,hg,funext fun i => ?_⟩
    fin_cases i
    · exact he.trans hx.symm
    exact hu.trans hy.symm
  · obtain ⟨g,hg,he,hu⟩ := sep _ _ hy hx
    refine ⟨g,hg,funext fun i => ?_⟩
    fin_cases i
    · exact hu.trans hx.symm
    exact he.trans hy.symm
  · obtain ⟨g,hg,he,hu⟩ := sep _ _ hx hy
    refine ⟨g,hg,funext fun i => ?_⟩
    fin_cases i
    · exact he.trans hx.symm
    exact hu.trans hy.symm
  obtain ⟨g,hg,he,hu⟩ := sep (z 0) (mirror (z 1)) hx (by rw [hf,hy]; rfl)
  rw [h _ hg,Bool.not_eq_false'] at hu
  refine ⟨g,hg,funext fun i => ?_⟩
  fin_cases i
  · exact he.trans hx.symm
  exact hu.trans hy.symm

def symRank (H : ℕ) (r : BitString n → ℕ) (i : Fin n) (x : BitString n) :=
  (r x + (H - r (mirror x)) + (x i).toNat) / 2

theorem symRank_sum (hr : ∀ x, r x ≤ H) (i : Fin n) (x : BitString n) :
    symRank H r i x + symRank H r i (mirror x) = H := by
  have hl := hr x
  have hh := hr (mirror x)
  simp only [symRank,mirror_mirror,show mirror x i = !(x i) by rfl]
  cases x i <;> simp only [Bool.toNat_false,Bool.toNat_true,Bool.not_false,Bool.not_true] <;> omega

theorem symRank_mono (H : ℕ) (hm : Monotone r) (i : Fin n) : Monotone (symRank H r i) := by
  intro x y h
  have he : (x i).toNat ≤ (y i).toNat := by
    have ht := Bool.le_iff_imp.mp (h i)
    cases hx : x i <;> cases hy : y i <;> simp_all
  have hu := hm (mirror_le h)
  have hv := hm h
  unfold symRank
  omega

theorem symRank_fits (hs : DualPool S) (hm : Monotone r) (hr : ∀ x, r x ≤ H)
    (ht : RankFits r S) (i : Fin n) : RankFits (symRank H r i) S := by
  intro x y h he f hf hx
  by_contra! hh
  have hy := Bool.eq_false_iff.mpr hh
  have h₁ : r x < r y := (hm h).lt_of_ne fun hu => hh (ht x y h hu f hf hx)
  have h₂ : r (mirror y) < r (mirror x) := by
    apply (hm (mirror_le h)).lt_of_ne
    intro hu
    have hv := ht _ _ (mirror_le h) hu f hf (by rw [hs _ hf,hy]; rfl)
    rw [hs _ hf,hx] at hv
    contradiction
  have hv := hr (mirror x)
  unfold symRank at he
  cases hx' : x i <;> cases hy' : y i <;>
    simp only [hx',hy',Bool.toNat_false,Bool.toNat_true] at he
  all_goals first | omega | exact Bool.false_ne_true (hy'.symm.trans (Bool.le_iff_imp.mp (h i) hx'))

end QGCT.Gap.Slices
