module

public import QGCT.Consistency.Report

/-!
# A simultaneous family of tests at every large input length

The two padding parameters depend on the input length alone. The
machine, candidate answers, and edited positions can be chosen later.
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

theorem scale (hm : 180224 ≤ m) : 16*Parity.factor m ≤ m := by
  unfold Parity.factor
  by_cases hs : m.size ≤ 18
  · rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 8192 (Nat.add_le_add_right hs 4)).trans hm
  have hp : ∀ i : ℕ, 18 ≤ i → 8192*(i+5) ≤ 2^i := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  have hu := (hp (m.size-1) (by omega)).trans (Nat.lt_size.mp (by omega : m.size-1 < m.size))
  rw [← Nat.mul_assoc,show m.size+4 = m.size-1+5 by omega]
  exact hu

structure Scene (m d p q h : ℕ) : Prop where
  width : 16 ≤ h
  dimension : d = 2*h
  placed : Parity.length d p q = m
  half : m ≤ 2*gapLength p q
  height : h = Parity.size m
  sufficient : ∀ b : ℕ, 16384*(m.size+4)*b < m^2 → 8*b < gapLength p q*h

theorem every_length (hm : 180224 ≤ m) :
    ∃ p q, Scene m (2*Parity.size m) p q (Parity.size m) := by
  have hk := scale hm
  have hx : 8*Parity.factor m ≤ m := by omega
  obtain ⟨p,q,he,hg⟩ := Parity.every_length hx
  have hh : 16 ≤ Parity.size m :=
    (Nat.le_div_iff_mul_le (by unfold Parity.factor; omega : 0 < Parity.factor m)).mpr hk
  have hu := (Parity.size_bounds hx).2.2
  refine ⟨p,q,hh,rfl,he,hg,rfl,?_⟩
  intro b hb
  by_contra! hn
  have hc : m^2 ≤ 16384*(m.size+4)*b := by
    calc
      _ ≤ (2*gapLength p q) * (2*Parity.size m*Parity.factor m) :=
        by rw [pow_two]; exact Nat.mul_le_mul hg hu.le
      _ = 4*Parity.factor m*(gapLength p q*Parity.size m) := by ring
      _ ≤ 4*Parity.factor m*(8*b) := Nat.mul_le_mul_left _ hn
      _ = _ := by unfold Parity.factor; ring
  exact hb.not_ge hc

theorem Scene.dim (H : Scene m d p q h) : 0 < d := by
  have := H.width
  have := H.dimension
  omega

def light (m b : ℕ) := 16384*(m.size+4)*b < m^2

theorem Scene.force [Finite Q] (H : Scene m d p q h) (R : Reports P F m T S)
    (hb : light m (costBits k Q T S*T)) {E : Finset Word} (he : Edits F G E m) :
    2^d < 2^h + E.card + (signals G E d p q).card ∧
    2^d < 2^h + E.card + (signals (calibrate G) E d p q).card :=
  ⟨R.forces H.placed H.width (H.sufficient _ hb) he,
    R.strict H.placed H.dim H.width (H.sufficient _ hb) he⟩

theorem Scene.cheap (H : Scene m d p q h) (R : Cheap F m b)
    (hb : light m b) {E : Finset Word} (he : Edits F G E m) :
    2^d < 2^h + E.card + (signals G E d p q).card ∧
    2^d < 2^h + E.card + (signals (calibrate G) E d p q).card := by
  obtain ⟨k,Q,hQ,M,T,S,hs,hc⟩ := R
  exact H.force (deterministic hs) (lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) hb) he


end Panel

end QGCT.Consistency
