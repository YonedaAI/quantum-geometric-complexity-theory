module

public import QGCT.Swap.Failures

/-!
# Simultaneous bounds from a single measured Boolean difference
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Swap

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
open QGCT.Consistency.Width (Regular Aligned Step Adjacent Breach Calibrated)
open QGCT.Triples (Window At)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}
local notation "liftName" => QGCT.Triples.address

open PolynomialPanel
variable {a : Move} {b : Bool} {S : Finset (BitString d)} {h : ℕ}
  {E : Finset Word} {g : Word → Bool} {answer : Bool → Bool}

def index (S : Finset (BitString d)) (hs : S.card = 2^h) : Fin (2^h) ≃ ↥S :=
  (finCongr (hs.symm.trans (Fintype.card_coe _).symm)).trans (Fintype.equivFin _).symm

def cloud (hd : 0 < d) (hs : S.card = 2^h) (hp : ∀ v ∈ S, Pair f v a b) :
    Relay.Cloud f (length d) (2^h) where
  base := word (index S hs 0).val (neg a)
  sample i := word (index S hs i).val (pos a)
  base_length := word_length hd _ (lanes a).2
  sample_length _ := word_length hd _ (lanes a).1
  dark := (hp _ (index S hs 0).property).2.1
  light i := (hp _ (index S hs i).property).1
  same i := (hp _ (index S hs i).property).2.2.1.trans
    (hp _ (index S hs 0).property).2.2.2.symm
  orthogonal _ _ _ hu hv := (index S hs).injective (Subtype.ext (orthogonal hu hv))

variable (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]
variable {v : Langlands.Arithmetic.Place K} {D : Type*} [PseudoMetricSpace D]

theorem pressure (hv : Odd (Langlands.Arithmetic.degree v)) (u w : D)
    (hd : 0 < d) (hs : S.card = 2^h) (hp : ∀ v ∈ S, Pair f v a b) :
    Joint.Pressure K p v u w f (length d) b h := by
  have he := Joint.pressure (x:=u) (y:=w) K p hv (cloud hd hs hp)
  rw [show f (cloud hd hs hp).base = b from (hp _ (index S hs 0).property).2.2.2] at he
  exact he

theorem payload {R : Finset (BitString d)} (hv : Odd (Langlands.Arithmetic.degree v)) (u w : D)
    (hd' : 0 < d) (hh : ∀ v ∈ R, ∃ m : Move × Bool, Pair f v m.1 m.2)
    (hm : 6*(2^h-1) + E.card < R.card)
    (hg : ∀ x, x.length = length d → x ∉ E → g x = answer (f x)) :
    ∃ (a : Move) (b : Bool) (S : Finset (BitString d)),
      S.card = 2^h ∧ S ⊆ clean R E ∧
      (∀ j ∈ S, Pair f j a b ∧ Pair g j a (answer b)) ∧
      Joint.Pressure K p v u w f (length d) b h ∧
      Joint.Pressure K p v u w g (length d) (answer b) h ∧
      (Calibrated {x | g x = true} → Faults g a (answer b) S E) := by
  obtain ⟨a,b,S,hs,hS,hp⟩ := select_any hd' hh hm hg
  have hf (j) (hj : j ∈ S) := (hp _ hj).1
  have hh (j) (hj : j ∈ S) := (hp _ hj).2
  exact ⟨a,b,S,hs,hS,hp,pressure K p hv u w hd' hs hf,pressure K p hv u w hd' hs hh,
    fun hc => faults hd' hh hc hS⟩

theorem transfer (hv : Odd (Langlands.Arithmetic.degree v)) (u w : D)
    (hk : Threshold (response f) (length d) k) (hd : k+2*r < d)
    (hm : 6*(2^h-1) + E.card < (ball d r).card)
    (hg : ∀ x, x.length = length d → x ∉ E → g x = answer (f x)) :
    ∃ (a : Move) (b : Bool) (S : Finset (BitString d)),
      S.card = 2^h ∧ S ⊆ clean (errors f d) E ∧
      (∀ j ∈ S, Pair f j a b ∧ Pair g j a (answer b)) ∧
      Joint.Pressure K p v u w f (length d) b h ∧
      Joint.Pressure K p v u w g (length d) (answer b) h ∧
      (Calibrated {x | g x = true} → Faults g a (answer b) S E) :=
  payload K p hv u w (by omega) (fun _ hj => pair (by omega) hj)
    (hm.trans_le (error_bound hk hd)) hg
end QGCT.Swap
