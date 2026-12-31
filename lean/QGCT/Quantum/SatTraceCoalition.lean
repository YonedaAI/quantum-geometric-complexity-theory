module

public import QGCT.Quantum.SatTraceDictionary

/-!
# A common set of rejecting splices for exponentially many chosen cuts
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

variable {S T U : Block n k} {s t : Signs n k} {x y : BitString n}
    {X : Finset (BitString n)} {I : Type}

variable {K : Type} [Field K] {A : Type} [Fintype A]
    {q : Program signature (288*m) k}

/-- All listed cuts reject in the prescribed orientation. -/
def repel (p : Program signature n k) (x : BitString n) (J : Finset (Block n k)) :=
  (J.biUnion (fun S => crossing p S x))ᶜ

lemma reverse_mix (S : Block n k) (s t : Signs n k) :
    mix S s t = mix Sᶜ t s := by
  funext w
  by_cases e : w ∈ S <;> simp [mix,e]

lemma repel_iff {J : Finset (Block n k)} : y ∈ repel p x J ↔
    ∀ S ∈ J, ¬Accepts p (mix S (trace p y) (trace p x)) := by
  simp [repel,crossing]

def twoWays (J : Finset (Block n k)) : Finset (Block n k) := J ∪ J.image (·ᶜ)

lemma both_ways {J : Finset (Block n k)} : y ∈ repel p x (twoWays J) ↔
    ∀ S ∈ J, ¬Accepts p (mix S (trace p y) (trace p x)) ∧
      ¬Accepts p (mix S (trace p x) (trace p y)) := by
  rw [repel_iff]
  constructor
  · intro h S hS
    refine ⟨h S (mem_union_left _ hS),?_⟩
    rw [reverse_mix]
    exact h Sᶜ (mem_union_right _ (mem_image_of_mem _ hS))
  intro h S hS
  rcases mem_union.mp hS with he|he
  · exact (h _ he).1
  obtain ⟨T,ht,rfl⟩ := mem_image.mp he
  rw [reverse_mix,compl_compl]
  exact (h _ ht).2

lemma bad_card (h : Overlap p) (x : BitString n) (J : Finset (Block n k))
    (hb : ∀ S ∈ J, Balanced d S) :
    (repel p x (twoWays J))ᶜ.card ≤ (J.card + J.card) * 2^(n-d) := by
  rw [repel,compl_compl]
  have hc : (twoWays J).card ≤ J.card + J.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  refine card_biUnion_le.trans (le_trans ?_ (Nat.mul_le_mul_right _ hc))
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun S hS => crossing_card h ?_ x
  rcases mem_union.mp hS with e|e
  · exact hb _ e
  obtain ⟨T,ht,rfl⟩ := mem_image.mp e
  exact ⟨(hb _ ht).2,by rw [compl_compl];exact (hb _ ht).1⟩

/-- The same nonexceptional x works against every family of up to 2^(22m)
cuts, including choices made after seeing x and the test. Every counted y
forces rejection on both mixed words at every cut in the family. -/
theorem Good.repel_bound (hq : Good m q) (hm : 0 < m)
    {f : BitString (288*m) → A → Bool} {x : BitString (288*m)}
    (hx : x ∉ exceptions K f) (J : Finset (Block (288*m) k))
    (hj : J.card ≤ 2^(22*m)) (hb : ∀ S ∈ J, Balanced (96*m) S)
    {g : BitString (288*m) → K} (hg : g ∈ products K f (tests m (Fintype.card A)))
    (he : g x ≠ 0) :
    2^(215*m) < (nonzero g ∩ repel q x (twoWays J)).card := by
  have hbad := bad_card hq.2 x J hb
  have hu : J.card + J.card ≤ 2^(22*m+1) := by rw [pow_succ];omega
  have ht := hbad.trans (Nat.mul_le_mul_right _ hu)
  rw [← pow_add] at ht
  have hf := ht.trans (Nat.pow_le_pow_right (by decide) (show
    22*m+1+(288*m-96*m) ≤ 215*m by omega))
  have hs : nonzero g ⊆ (nonzero g ∩ repel q x (twoWays J)) ∪ (repel q x (twoWays J))ᶜ := by
    intro y hy
    by_cases h : y ∈ repel q x (twoWays J)
    · exact mem_union_left _ (mem_inter.mpr ⟨hy,h⟩)
    exact mem_union_right _ (mem_compl.mpr h)
  have hw := ((card_le_card hs).trans (card_union_le _ _)).trans (Nat.add_le_add_left hf _)
  have hh := many_support hx hg he
  have h₂ : 2^(215*m+1) ≤ 2^(216*m) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at h₂
  omega

end QGCT.Quantum.SatTrace
