module

public import QGCT.Masking.NoiseLowCost

/-!
# Degree by finite differences for field-valued words

A linear word times a degree below d word has degree below d+1.
Squaring over a binary extension preserves the degree bound. These
rules control odd powers without expanding any coordinate polynomials.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {n r m : ℕ} {K : Type*} [Field K] {p q l : BitString n → K}

def increment (p : BitString n → K) (v : BitString n) (x : BitString n) :=
  p (shift v x) - p x

def FieldLow : ℕ → (BitString n → K) → Prop
  | 0, u => ∀ x, u x = 0
  | r+1, u => ∀ v, FieldLow r (increment u v)

theorem FieldLow.zero (r : ℕ) : FieldLow r (fun _ : BitString n => (0:K)) := by
  induction r with
  | zero => exact fun _ => rfl
  | succ r ih =>
    intro v
    have he : increment (fun _ : BitString n => (0:K)) v = fun _ => 0 := by
      funext; simp [increment]
    rwa [he]

theorem FieldLow.const (r : ℕ) (a : K) : FieldLow (r+1) (fun _ : BitString n => a) := by
  intro v
  have he : increment (fun _ : BitString n => a) v = fun _ => 0 := by funext; simp [increment]
  rw [he]
  exact FieldLow.zero _

theorem FieldLow.add (hp : FieldLow r p) (hq : FieldLow r q) :
    FieldLow r (fun x => p x + q x) := by
  induction r generalizing p q with
  | zero => intro x; simp [hp x,hq x]
  | succ r ih =>
    intro v
    have he : increment (fun x => p x + q x) v =
        fun x => increment p v x + increment q v x := by funext; unfold increment;ring
    rw [he]
    exact ih (hp v) (hq v)

theorem FieldLow.sum {I : Type*} (A : Finset I) (u : I → BitString n → K)
    (h : ∀ i ∈ A, FieldLow r (u i)) : FieldLow r (fun x => ∑ i ∈ A, u i x) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using (FieldLow.zero (n := n) (K := K) r)
  | @insert i A hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem FieldLow.translate (hp : FieldLow r p) (v : BitString n) :
    FieldLow r (fun x => p (shift v x)) := by
  induction r generalizing p with
  | zero => intro x; exact hp _
  | succ r ih =>
    intro u
    have he : increment (fun x => p (shift v x)) u =
        fun x => increment p u (shift v x) := by
      funext; simp only [increment,shift_assoc,shift_comm v u]
    rw [he]
    exact ih (hp u)

theorem FieldLow.post (hp : FieldLow r p) (φ : K → K)
    (hφ : ∀ x y, φ (x - y) = φ x - φ y) : FieldLow r (fun x => φ (p x)) := by
  induction r generalizing p with
  | zero =>
    intro x
    simp only [hp x]
    simpa using hφ 0 0
  | succ r ih =>
    intro v
    have he : increment (fun x => φ (p x)) v = fun x => φ (increment p v x) := by
      funext; simp [increment,hφ]
    rw [he]
    exact ih (hp v)

theorem FieldLow.mono (hp : FieldLow r p) : FieldLow (r+1) p := by
  intro v
  have he : increment p v = fun x => p (shift v x) + -p x := by
    funext; simp [increment,sub_eq_add_neg]
  rw [he]
  exact (hp.translate v).add (hp.post Neg.neg (by intros; ring))

theorem FieldLow.mul_linear (hp : FieldLow r p)
    (hl : ∀ v x, l (shift v x) = l x + l v) :
    FieldLow (r+1) (fun x => l x * p x) := by
  induction r generalizing p with
  | zero =>
    have he : (fun x => l x * p x) = (fun _ => 0) := by funext x; simp [hp x]
    rw [he]
    exact FieldLow.zero _
  | succ r ih =>
    intro v
    have he : increment (fun x => l x * p x) v =
        fun x => l x * increment p v x + l v * p (shift v x) := by
      funext; simp only [increment,hl]; ring
    rw [he]
    exact (ih (hp v)).add ((hp.translate v).post (fun y => l v * y)
      (fun x y => mul_sub _ x y))

variable [Algebra (ZMod 2) K]

theorem FieldLow.square (hp : FieldLow r p) : FieldLow r (fun x => p x ^ 2) := by
  simpa only [FiniteField.frobeniusAlgHom_apply,ZMod.card] using
    hp.post (FiniteField.frobeniusAlgHom (ZMod 2) K) (map_sub _)

theorem FieldLow.coordinate (hp : FieldLow r p) (b : BinaryBasis m K) (j : Fin m) :
    Low r (fun x => coord b j (p x)) := by
  induction r generalizing p with
  | zero => intro x; simp [hp x]
  | succ r ih =>
    intro v
    have he : diff (fun x => coord b j (p x)) v =
        fun x => coord b j (increment p v x) := by
      funext x
      have hh := coord_add b j (p x) (p (shift v x)-p x)
      rw [add_sub_cancel] at hh
      rw [diff,combine,translates,increment,hh]
      simp
    rw [he]
    exact ih (hp v)

end Noise

end QGCT.Masking
