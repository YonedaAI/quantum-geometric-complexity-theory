module

public import QGCT.Consistency.Outside

/-!
# Obstructions for arbitrary selection by suffix

The selector can use the entire suffix without charge. It can
change every answer on shorter inputs, and can erase an arbitrary
small set of observations. Almost every suffix still forces an
executable local violation against every such completion.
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

variable {I : Type*} [Fintype I] {L : I → Set Word}
  {E : Finset Word} {f : Word → Bool}

structure Origin (f : Word → Bool) (E : Finset Word) (m p q : ℕ) (u v : BitString d)
    (x y z : Word) : Prop where
  first : Item m p q v E x
  second : Item m p q v E y
  third : Item m p q v E z
  fault : Fault {w | f w = true} 3 (raw d) (4*d+2) (Parity.length d p q) (suffix p q v) x y z
  detected : conflict x y z (f x) (f y) (f z) = true
  descends : x.Sublist (Parity.word p q u v)
  error : ¬ Right {w | f w = true} x
  same : f x = f (Parity.word p q u v)

theorem Scene.origin (H : Scene m d p q h) (hv : v ∈ outside L E d p q)
    (hu : ¬ Right {w | f w = true} (Parity.word p q u v)) :
    ∃ x y z, Origin f E m p q u v x y z := by
  obtain ⟨x,y,z,hf,hr,he,hs⟩ := (root u v rfl).propagate (units p q v) hu
  refine ⟨x,y,z,H.item hf.first (outside_avoid hv hf.first),
    H.item hf.second (outside_avoid hv hf.second),
    H.item hf.third (outside_avoid hv hf.third),hf,hf.executable _ (fun _ => Iff.rfl),
    hs,hr,?_⟩
  exact Bool.eq_iff_iff.mpr he

theorem Scene.both (H : Scene m d p q h) (hv : v ∈ outside L E d p q)
    (hm : Matches L E p q v {w | f w = true}) :
    ∃ u, ¬ Right {w | f w = true} (Parity.word p q u v) ∧
      (∃ x y z, Origin f E m p q u v x y z) ∧
      ∃ x y z, Origin (checked f) E m p q u v x y z ∧
        ∃ r < 8*d, Test f E m p q r v x y z := by
  obtain ⟨u,hu⟩ := hm.wrong hv
  have hc : ¬ Right {w | checked f w = true} (Parity.word p q u v) := by
    simpa [Right,checked,thin_iff,nonthin u v H.dim] using hu
  obtain ⟨x,y,z,ho⟩ := H.origin hv hc
  have hx (w) (h : Thin w) : w ∈ {w | checked f w = true} ↔ leaf w = true := by
    simp [checked,thin_iff,h]
  obtain ⟨hs,h₁,h₂,h₃,he,hl,hn⟩ := ho.fault.strict (hx x)
  obtain ⟨r,hr,ht⟩ := ho.first.tagged.parent ho.second.tagged hl
  refine ⟨u,hu,H.origin hv hu,x,y,z,ho,r,hr,ho.first,ho.second,ho.third,hs,
    ⟨h₁,h₂,h₃⟩,ht.trans H.placed,?_,he,?_,ho.detected⟩
  · rw [Nat.succ_mul,← H.placed]
    omega
  intro he'
  apply hn
  simp [he']

def Selects (L : I → Set Word) (E : Finset Word) (d p q : ℕ) (f : Word → Bool) :=
  ∀ v : BitString d, Matches L E p q v {w | f w = true}

theorem Scene.deficit (H : Scene m d p q h) (hs : ∀ i, Sparse (L i) d p q h)
    (hf : Selects L E d p q f) :
    2^d ≤ Fintype.card I*(2^h-1) + E.card +
      (signals (calibrate {w | f w = true}) E d p q).card := by
  apply (outside_many hs E).trans
  exact Nat.add_le_add_left (card_le_card (fun v hv =>
    ((hf v).calibrated H.dim).triggers hv)) _

theorem Scene.menu (H : Scene m d p q h) (hs : ∀ i, Sparse (L i) d p q h)
    (hf : Selects L E d p q f) {t : ℕ}
    (ht : Fintype.card I*(2^h-1) + E.card + 8*d*t < 2^d) :
    ∃ r < 8*d, ∃ V : Finset (BitString d), t < V.card ∧
      ∀ v ∈ V, ∃ x y z, Test f E m p q r v x y z := by
  apply H.tests
  have := H.deficit hs hf
  omega

theorem Scene.universal (H : Scene m d p q h) (hs : ∀ i, Sparse (L i) d p q h)
    (E : Finset Word) :
    ∃ V : Finset (BitString d), 2^d ≤ Fintype.card I*(2^h-1) + E.card + V.card ∧
      ∀ v ∈ V, ∀ f : Word → Bool, Matches L E p q v {w | f w = true} →
      ∃ u, ¬ Right {w | f w = true} (Parity.word p q u v) ∧
        (∃ x y z, Origin f E m p q u v x y z) ∧
        ∃ x y z, Origin (checked f) E m p q u v x y z ∧
          ∃ r < 8*d, Test f E m p q r v x y z :=
  ⟨outside L E d p q,outside_many hs E,fun _ hv _ hm => H.both hv hm⟩


end Panel

end QGCT.Consistency
