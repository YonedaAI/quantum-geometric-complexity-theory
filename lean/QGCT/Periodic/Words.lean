module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Short periodic words on a family of alphabets

A word of period at most L is kept once, regardless of the number
of different periods at which it closes. Its label selects an
alphabet. Empty and repeated alphabets are allowed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


variable {A : Type*} {x : A → ℕ} {L d : ℕ}

def Short (L : ℕ) {B : Type*} (f : ℕ → B) :=
  ∃ n, 0 < n ∧ n ≤ L ∧ Function.Periodic f n

abbrev Space (x : A → ℕ) (L : ℕ) :=
  Σ a : A, {f : ℕ → Fin (x a) // Short L f}

abbrev Strings (x : A → ℕ) (d : ℕ) := Σ a : A, Fin d → Fin (x a)

def repeatWord {B : Type*} (hd : 0 < d) (f : Fin d → B) (i : ℕ) : B :=
  f ⟨i % d,Nat.mod_lt _ hd⟩

theorem periodic {B : Type*} (hd : 0 < d) (f : Fin d → B) :
    Function.Periodic (repeatWord hd f) d := by
  intro i
  simp [repeatWord]

theorem reduce {B : Type*} {f : ℕ → B} (hf : Function.Periodic f d) (i : ℕ) :
    f (i % d) = f i := by
  have h := (hf.nat_mul (i/d)) (i%d)
  rw [Nat.cast_id,Nat.mul_comm (i/d),Nat.mod_add_div] at h
  exact h.symm

def expand (hd : 0 < d) (hl : d ≤ L) (w : Strings x d) : Space x L :=
  ⟨w.1,repeatWord hd w.2,d,hd,hl,periodic hd w.2⟩

def cover (x : A → ℕ) (L : ℕ) (w : Σ i : Fin L, Strings x (i.val+1)) : Space x L :=
  expand (Nat.succ_pos _) w.1.isLt w.2

theorem onto (x : A → ℕ) (L : ℕ) : Function.Surjective (cover x L) := by
  rintro ⟨a,f,hf⟩
  obtain ⟨_|n,hn,hl,hper⟩ := hf
  · exact (Nat.lt_irrefl _ hn).elim
  refine ⟨⟨⟨n,hl⟩,a,fun i => f i.val⟩,?_⟩
  have he : repeatWord hn (fun i => f i.val) = f := funext (reduce hper)
  simp only [cover,expand,he]

instance spaceFinite [Finite A] : Finite (Space x L) :=
  Finite.of_surjective _ (onto x L)

noncomputable instance spaceFintype [Fintype A] : Fintype (Space x L) := Fintype.ofFinite _

theorem strings_card [Fintype A] (x : A → ℕ) (d : ℕ) :
    Fintype.card (Strings x d) = ∑ a, x a ^ d := by
  simp [Strings,Fintype.card_sigma]

theorem upper [Fintype A] (x : A → ℕ) (L : ℕ) :
    Fintype.card (Space x L) ≤ ∑ i : Fin L, ∑ a, x a ^ (i.val+1) := by
  apply (Fintype.card_le_of_surjective _ (onto x L)).trans_eq
  rw [Fintype.card_sigma]
  simp_rw [strings_card]

end QGCT.Periodic
