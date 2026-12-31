module

public import QGCT.Cycles.SatCloudAlgebra

/-!
# Adaptive labels and algebraic certificates

A pointwise certificate is allowed to depend on its input. Its cost can
be measured by the order of a polynomial supported in one label class.
This covers adaptive tests with arbitrary negative branches, and in
particular arbitrary parity queries on the raw word.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


variable {m : ℕ} {A : Type*} [Ring A]

def Support (A : Type*) [Ring A] (k : ℕ) (f : Word → Bool) (x : Word) :=
  ∃ g : Word → A, Low x.length k g ∧ g x ≠ 0 ∧
    ∀ y : Word, y.length = x.length → g y ≠ 0 → f y = f x

theorem Support.dark {x : Word} (h : Support A k f x)
    {F : BitString (k+1) → Word} (hF : Isolated F x) :
    NegativeColor f x.length (f x) := by
  obtain ⟨g,hg,he,hs⟩ := h
  by_contra hn
  apply he
  have hz := hg.rigid hF.1 hF.2.1 0 (fun u hu => by
    by_contra hne
    exact hn ⟨_,hF.2.1 u,hF.2.2.2 u hu,hs _ (hF.2.1 u) hne⟩)
  rwa [hF.2.2.1] at hz

theorem Peak.no_support {x : Word} (h : Peak f x (k+1)) :
    ¬ Support A k f x := by
  rintro ⟨g,hg,he,hs⟩
  obtain ⟨F,hF,hp⟩ := h
  have hz := hg.rigid hF.1 hF.2.1 0
    (fun u hu => Classical.byContradiction fun hne => hu ((hp u).mp (hs _ (hF.2.1 u) hne)))
  exact he (by rwa [hF.2.2.1] at hz)

theorem mixed_of_support {x : Word} (hp : x ∈ sat.language)
    (h : k < x.length * (4*x.length+9)) (hc : ∀ j, Support A k f (tag x j)) (q : ℕ) :
    Mixed f x.length q := by
  refine mixed_of_reflection rfl hp (fun j => ?_) q
  obtain ⟨F,hF⟩ := tag_isolated x j h
  simpa only [tag_length] using (hc j).dark hF

inductive Adaptive (A : Type*) [Ring A] (n : ℕ) : (Word → Bool) → ℕ → Prop where
  | leaf (b : Bool) (k : ℕ) : Adaptive A n (fun _ => b) k
  | test {r k : ℕ} {b g h : Word → Bool} (p : Low n r (embed A ∘ b))
      (yes : Adaptive A n g k) (no : Adaptive A n h k) :
      Adaptive A n (fun x => if b x then g x else h x) (r+k)

theorem Adaptive.low (h : Adaptive A n f k) : Low n k (embed A ∘ f) := by
  induction h with
  | leaf b k => exact Low.constant _ _ (embed A b)
  | @test r k b g h p _ _ ih₁ ih₂ =>
    exact (ih₁.branch ih₂ p).congr fun x _ => by cases he : b x <;> simp [he]

theorem Adaptive.mixed [Nontrivial A] (h : Adaptive A (QGCT.Relay.width m) f k)
    (hm : 2 ≤ m) (hk : k < m * (4*m+9)) (q : ℕ) : Mixed f m q :=
  Low.mixed (embed_injective _) h.low hm hk q

def parityQuery (S : Finset (Fin n)) (b : Bool) (x : Word) :=
  b + ∑ i ∈ S, (x[i.val]?).getD false

theorem parity_low (S : Finset (Fin n)) (b : Bool) :
    Low n 1 (embed Bool ∘ parityQuery S b) := by
  have hs : Low n 1 (fun x : Word => ∑ i ∈ S, (x[i.val]?).getD false) := by
    refine Low.family (a := fun i : S => fun x : Word => (x[i.val.val]?).getD false)
      (fun i => ?_) (fun x _ => ?_)
    · exact ⟨{i.val},by simp,fun x y _ _ h => congrArg (fun t : Option Bool => t.getD false)
        (h i.val (mem_singleton_self _))⟩
    simp only [← sum_attach S (fun i => (x[i.val]?).getD false),attach_eq_univ]
  refine ((Low.constant n 1 b).add hs).congr (fun x _ => ?_)
  change embed Bool (parityQuery S b x) = parityQuery S b x
  cases parityQuery S b x <;> rfl

theorem Adaptive.parity {g h : Word → Bool} (S : Finset (Fin n)) (b : Bool)
    (yes : Adaptive Bool n g k) (no : Adaptive Bool n h k) :
    Adaptive Bool n (fun x => if parityQuery S b x then g x else h x) (k+1) := by
  rw [Nat.add_comm]
  exact Adaptive.test (parity_low S b) yes no


end CloudGeometry

end QGCT.Cycles
