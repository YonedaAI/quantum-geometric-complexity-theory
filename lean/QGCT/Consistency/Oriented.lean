module

public import QGCT.Consistency.Certificate

/-!
# Local obstructions for nondeterminism on either answer

Every program in a menu may choose separately between certification
of positive and of negative answers. Each certified answer needs
just one short branch and all other accepting branches can be
arbitrarily expensive.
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

open Trail

variable {N : MultiTapeNTM k Bool Q} {e : Bool}

def direction (e : Bool) (F : Set Word) := if e then F else Fᶜ

theorem direction_eq (e : Bool) {z : Point d} (hz : z ∈ cells (honest F d p q)) :
    input p q z ∈ direction e F ↔ Parity.target z = e := by
  have hr : input p q z ∈ F ↔ Parity.target z = true :=
    ((mem_filter.mp (mem_cells.mp hz)).2 _ : Right F _).trans (word_sat p q z.1 z.2)
  cases e <;> simp [direction,hr]

def branch (H : Paths.Supports N (direction e F) m T S) (he : Parity.length d p q = m) :
    Certificate N (honest F d p q) e p q T S where
  runs z := ((H _ ((word_length z.val.1 z.val.2).trans he)).1
    ((direction_eq e z.property.1).mpr z.property.2)).record
  sound z hz hh := (direction_eq e hz).mp ((H _ ((word_length z.1 z.2).trans he)).2 hh)

theorem path_sparse [Finite Q] (R : Paths.Supports N (direction e F) m T S)
    (he : Parity.length d p q = m) (hh : 2 ≤ h)
    (hb : costBits k Q T S*T < gapLength p q*(h-3)) : Sparse F d p q h :=
  lt_of_not_ge (fun hc => hb.not_ge ((branch R he).product hh hc))

def narrow (m b : ℕ) := 4096*(m.size+4)*b < m^2

theorem Scene.product (H : Scene m d p q h) :
    m^2 ≤ 2048*(m.size+4)*(gapLength p q*h) := by
  have hp : 0 < Parity.factor m := by unfold Parity.factor; omega
  have he : m < (h+1)*Parity.factor m := (Nat.div_lt_iff_lt_mul hp).mp
    (Nat.lt_succ_iff.mpr H.height.ge)
  have hw := H.width
  calc
    _ ≤ (2*gapLength p q) * (2*h*Parity.factor m) := by
      rw [pow_two]
      exact Nat.mul_le_mul H.half (he.le.trans (Nat.mul_le_mul_right _ (by omega)))
    _ = _ := by unfold Parity.factor; ring

theorem Scene.cutoff (H : Scene m d p q h) (hb : narrow m b) :
    b < gapLength p q*(h-3) := by
  by_contra! hn
  apply (lt_of_lt_of_le hb H.product).not_ge
  have hw := H.width
  calc
    _ ≤ 2048*(m.size+4)*(gapLength p q*(2*(h-3))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 4096*(m.size+4)*(gapLength p q*(h-3)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hn

theorem Scene.path [Finite Q] (H : Scene m d p q h)
    (R : Paths.Supports N (direction e F) m T S)
    (hb : narrow m (costBits k Q T S*T)) : Sparse F d p q h :=
  path_sparse R H.placed ((by decide : 2 ≤ 16).trans H.width) (H.cutoff hb)

def LightBranch (F : Set Word) (m : ℕ) :=
  ∃ (e : Bool) (k : ℕ) (Q : Type) (_ : Finite Q) (N : MultiTapeNTM k Bool Q) (T S : ℕ),
    Paths.Supports N (direction e F) m T S ∧ narrow m (costBits k Q T S*T)

theorem Scene.branches (H : Scene m d p q h) (R : LightBranch F m) :
    Sparse F d p q h := by
  obtain ⟨e,k,Q,hQ,N,T,S,hr,hb⟩ := R
  exact H.path hr hb


end Panel

end QGCT.Consistency
