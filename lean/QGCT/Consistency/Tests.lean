module

public import QGCT.Consistency.Levels

/-!
# Executable local failures at one pair of lengths

Only the unit-clause answers are calibrated. Every selected test
uses three distinct canonical inputs of width at most three. The
three observations used for one suffix cannot be used for another.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Catalog.Split.Parity

namespace Panel

variable {u v : BitString d}

open Coins

variable {Y : Finset (BitString d)} {h a T S : ℕ} {Q : Type}
  {P : MultiTapePTM k Bool Q}

variable {E : Finset Word} {r t : ℕ} {f : Word → Bool}

structure Item (m p q : ℕ) (v : BitString d) (E : Finset Word) (x : Word) : Prop where
  tagged : Tagged p q v x
  canonical : encCNF (formula x) = x
  width : ∀ C ∈ formula x, C ≠ [] ∧ C.length ≤ 3
  high : x.length ≤ m
  low : m ≤ 2*x.length
  untouched : x ∉ E

theorem Item.unique (hx : Item m p q v E x) (hy : Item m p q u E x) : v = u :=
  (separated d p q).unique hx.tagged hy.tagged

theorem Scene.item (H : Scene m d p q h) (hx : Tagged p q v x) (he : x ∉ E) :
    Item m p q v E x := by
  have hb : Band 3 (raw d) (4*d+2) (Parity.length d p q) (suffix p q v) x := hx
  have hl := hb.large
  rw [suffix_size] at hl
  refine ⟨hx,hb.canonical,hb.width (units _ _ _) (by decide),
    hb.length.trans_eq H.placed,?_,he⟩
  have := H.half
  omega

structure Test (f : Word → Bool) (E : Finset Word) (m p q r : ℕ) (v : BitString d)
    (x y z : Word) : Prop where
  first : Item m p q v E x
  second : Item m p q v E y
  third : Item m p q v E z
  genuine : Deletion.Split x y z
  distinct : x ≠ y ∧ x ≠ z ∧ y ≠ z
  level : x.length + r*delta (raw d) = m
  next : y.length + (r+1)*delta (raw d) = m
  siblings : y.length = z.length
  failed : checked f x ≠ (checked f y || checked f z)
  detected : conflict x y z (checked f x) (checked f y) (checked f z) = true

theorem Test.item (H : Test f E m p q r v x y z)
    {w : Word} (hw : w ∈ [x,y,z]) : Item m p q v E w := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact H.first
  · exact H.second
  exact H.third

theorem Test.disjoint {x' y' z' : Word} (H : Test f E m p q r v x y z)
    (H' : Test f E m p q t u x' y' z') (hu : v ≠ u) :
    List.Disjoint [x,y,z] [x',y',z'] :=
  fun _ ha hb => hu ((H.item ha).unique (H'.item hb))

theorem Scene.test (H : Scene m d p q h)
    (hv : v ∈ hits (calibrate {w | f w = true}) E d p q r) :
    ∃ x y z, Test f E m p q r v x y z := by
  obtain ⟨x,y,z,hf,hx,hy,hz,hr⟩ := (mem_filter.mp hv).2
  obtain ⟨hs,h₁,h₂,h₃,he,hl,hn⟩ := hf.strict (calibrated _)
  refine ⟨x,y,z,H.item hf.first hx,H.item hf.second hy,H.item hf.third hz,hs,
    ⟨h₁,h₂,h₃⟩,hr.trans H.placed,?_,he,?_,hf.executable _ (checked_iff f)⟩
  · rw [Nat.succ_mul,← H.placed]
    omega
  intro he'
  apply hn
  rw [checked_iff,checked_iff,checked_iff,he',Bool.or_eq_true]

theorem Scene.tests (H : Scene m d p q h)
    (hc : 8*d*t < (signals (calibrate {w | f w = true}) E d p q).card) :
    ∃ r < 8*d, ∃ V : Finset (BitString d), t < V.card ∧
      ∀ v ∈ V, ∃ x y z, Test f E m p q r v x y z := by
  obtain ⟨r,hr,hh⟩ := cluster hc
  exact ⟨r,hr,_,hh,fun _ hv => H.test hv⟩

theorem Scene.program (H : Scene m d p q h) (R : Cheap F m b) (hb : light m b)
    (he : Edits F {w | f w = true} E m) (ht : 2^h + E.card + 8*d*t ≤ 2^d) :
    ∃ r < 8*d, ∃ V : Finset (BitString d), t < V.card ∧
      ∀ v ∈ V, ∃ x y z, Test f E m p q r v x y z := by
  apply H.tests
  have := (H.cheap R hb he).2
  omega


end Panel

end QGCT.Consistency
