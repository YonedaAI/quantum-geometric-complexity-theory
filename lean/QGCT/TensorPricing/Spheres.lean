module

public import QGCT.TensorPricing.Six
public import Mathlib.Combinatorics.Pigeonhole

/-!
# Diagonal extraction by a sphere of directions

This is the sphere argument from the construction of progression-free
sets, applied directly to vector indices. Coordinates are ordinary
nonnegative integers and all selectors have coefficients zero and one.
There is no condition on the characteristic of the tensor field.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace QGCT.TensorPricing.Triangle.Spheres

variable {a d t r q : ℕ}

abbrev Box (d a : ℕ) := Fin d → Fin a

def energy (u : Box d a) : ℕ := ∑ i, (u i).val^2

def layer (u : Box d a) : Fin (d*a^2+1) :=
  ⟨energy u, Nat.lt_succ_of_le (by
    have h := sum_le_sum (s := univ) (f := fun i => (u i).val^2) (g := fun _ => a^2)
      (fun i _ => Nat.pow_le_pow_left (u i).isLt.le 2)
    simpa [energy] using h)⟩

theorem sphere_rigid {u v w : Box d a} (hu : energy u = energy v) (hw : energy w = energy v)
    (he : ∀ i, (u i).val + (w i).val = 2*(v i).val) :
    u = v ∧ w = v := by
  have lim (i : Fin d) :
      2*(v i).val^2 ≤ (u i).val^2 + (w i).val^2 := by
    have h : ((u i).val + (w i).val)^2 = (2*(v i).val)^2 := congrArg (fun x : ℕ => x^2) (he i)
    nlinarith only [h, sq_nonneg ((u i).val - (w i).val : ℤ)]
  have he' : ∑ i, 2*(v i).val^2 = ∑ i, ((u i).val^2 + (w i).val^2) := by
    rw [← mul_sum, sum_add_distrib]
    change 2*energy v = energy u + energy w
    rw [hu, hw, two_mul]
  have eq := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => lim i)).mp he'
  have both (i : Fin d) : u i = v i ∧ w i = v i := by
    have h : ((u i).val + (w i).val)^2 = (2*(v i).val)^2 := congrArg (fun x : ℕ => x^2) (he i)
    have e := eq i (mem_univ _)
    have hz : (u i).val = (w i).val := by
      rcases lt_trichotomy (u i).val (w i).val with h'|h'|h'
      · nlinarith only [h,e,sq_pos_of_ne_zero (show ((w i).val : ℤ) - (u i).val ≠ 0 by omega)]
      · exact h'
      · nlinarith only [h,e,sq_pos_of_ne_zero (show ((w i).val : ℤ) - (u i).val ≠ 0 by omega)]
    have := he i
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  exact ⟨funext fun i => (both i).1, funext fun i => (both i).2⟩

abbrev Labels (d a : ℕ) (y : Fin (d*a^2+1)) :=
  Box d (2*a) × {u : Box d a // layer u = y}

theorem large_layer (d a : ℕ) (h : (d*a^2+1)*t ≤ a^d) :
    ∃ y : Fin (d*a^2+1), (2*a)^d*t ≤ Fintype.card (Labels d a y) := by
  obtain ⟨y,hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card
    (layer (d := d) (a := a)) (n := t) (by simpa [Box] using h)
  refine ⟨y,?_⟩
  rw [Fintype.card_prod, Fintype.card_subtype]
  exact Nat.mul_le_mul (by simp [Box]) hy

variable {y : Fin (d*a^2+1)}

/-- For each origin and each step of the same squared length, select
a three-term progression on the box of side 4a. -/
def triple (j : Fin 3) (x : Labels d a y) : Box d (4*a) := fun i =>
  ⟨(x.1 i).val + j.val*(x.2.val i).val, by
    have h := Nat.mul_le_mul_right (x.2.val i).val (show j.val ≤ 2 by omega)
    omega⟩

theorem match_triples (x z w : Labels d a y)
    (hx : triple 0 x = triple 0 z) (hy : triple 1 x = triple 1 w)
    (hz : triple 2 z = triple 2 w) : x = z ∧ x = w := by
  have h₀ : x.1 = z.1 := by simpa [triple, funext_iff, Fin.ext_iff] using hx
  have h₁ (i : Fin d) :
      (x.1 i).val + (x.2.val i).val = (w.1 i).val + (w.2.val i).val := by
    simpa [triple] using congrArg Fin.val (congrFun hy i)
  have h₂ (i : Fin d) :
      (z.1 i).val + 2*(z.2.val i).val = (w.1 i).val + 2*(w.2.val i).val := by
    simpa [triple] using congrArg Fin.val (congrFun hz i)
  have hc (x : Labels d a y) : energy x.2.val = y.val := congrArg Fin.val x.2.property
  have he (i : Fin d) : (x.2.val i).val + (w.2.val i).val = 2*(z.2.val i).val := by
    have h := h₁ i
    rw [h₀] at h
    have := h₂ i
    omega
  obtain ⟨hv,hw⟩ := sphere_rigid ((hc x).trans (hc z).symm) ((hc w).trans (hc z).symm) he
  have ht := hv.trans hw.symm
  refine ⟨Prod.ext h₀ (Subtype.ext hv), Prod.ext ?_ (Subtype.ext ht)⟩
  funext i
  have h := h₁ i
  rw [ht] at h
  exact Fin.ext (Nat.add_right_cancel h)

theorem supports (K : Type*) [Field K] (d a : ℕ) (h : (d*a^2+1)*t ≤ a^d)
    (hr : r ≤ (2*a)^d*t) (hq : (4*a)^d ≤ q) :
    Supports K q q q r := by
  obtain ⟨y,hy⟩ := large_layer d a h
  obtain ⟨e⟩ : Nonempty (Fin r ↪ Labels d a y) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hr.trans hy)
  obtain ⟨u⟩ : Nonempty (Box d (4*a) ↪ Fin q) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Box] using hq)
  let f := fun j i => u (triple j (e i))
  apply supports_matching K (f 0) (f 1) (f 2)
  intro i j k h₁ h₂ h₃
  obtain ⟨ha,hb⟩ := match_triples (e i) (e j) (e k)
    (u.injective h₁) (u.injective h₂) (u.injective h₃)
  exact ⟨e.injective ha, e.injective hb⟩

end QGCT.TensorPricing.Triangle.Spheres
