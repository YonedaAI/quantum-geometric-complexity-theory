module

public import QGCT.Lacunary.Triangle
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Common integer multipliers for polynomial truncations
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset Filter Topology MvPolynomial

namespace QGCT.Lacunary

def Clears (m : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, (m:ℝ) * x = z

variable {m n : ℕ} {x y : ℝ}

theorem Clears.raise (h : Clears m x) (hd : m ∣ n) : Clears n x := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨a,rfl⟩ := hd
  refine ⟨(a:ℤ)*z,?_⟩
  push_cast
  rw [← hz]
  ring

theorem Clears.add (hx : Clears m x) (hy : Clears m y) : Clears m (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b,by rw [mul_add,ha,hb,Int.cast_add]⟩

theorem Clears.sub (hx : Clears m x) (hy : Clears m y) : Clears m (x-y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a-b,by rw [mul_sub,ha,hb,Int.cast_sub]⟩

theorem Clears.mul (hx : Clears m x) (hy : Clears n y) : Clears (m*n) (x*y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a*b,by rw [Nat.cast_mul,Int.cast_mul,← ha,← hb]; ring⟩

theorem Clears.pow (hx : Clears m x) (k : ℕ) : Clears (m^k) (x^k) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨a^k,by rw [Nat.cast_pow,Int.cast_pow,← ha,mul_pow]⟩

theorem Clears.rat (a : ℚ) : Clears a.den a := by
  refine ⟨a.num,?_⟩
  rw [Rat.cast_def,mul_comm,div_mul_cancel₀ _ (by exact_mod_cast a.den_ne_zero)]

theorem Clears.sum {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h : ∀ i ∈ s, Clears m (f i)) : Clears m (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem Clears.prod {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h : ∀ i ∈ s, Clears m (f i)) : Clears (m^s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact (h _ (mem_insert_self ..)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem Clears.gap (hx : Clears m x) (hne : x ≠ 0) (hm : 0 < m) : 1 ≤ (m:ℝ) * |x| := by
  obtain ⟨z,hz⟩ := hx
  have hn : z ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (show (m:ℝ) ≠ 0 by positivity) hne (by rw [hz,Int.cast_zero])
  rw [← abs_of_pos (show (0:ℝ) < m by positivity),← abs_mul,hz]
  exact_mod_cast (show (1:ℤ) ≤ |z| from Int.add_one_le_of_lt (abs_pos.mpr hn))

def Moderate (D : ℕ → ℕ) (x : ℕ → ℝ) :=
  ∃ c r : ℕ, 0 < c ∧ ∀ᶠ n in atTop, Clears (c * D n ^ r) (x n)

variable {ι : Type*} {D : ℕ → ℕ} {f g : ℕ → ℝ}

theorem Moderate.const (D : ℕ → ℕ) (a : ℚ) : Moderate D (fun _ => a) :=
  ⟨a.den,0,a.den_pos,Eventually.of_forall fun _ => by simp [Clears.rat]⟩

theorem Moderate.add (hf : Moderate D f) (hg : Moderate D g) : Moderate D (fun n => f n + g n) := by
  obtain ⟨c,r,hc,h⟩ := hf
  obtain ⟨d,s,hd,g⟩ := hg
  refine ⟨c*d,r+s,mul_pos hc hd,?_⟩
  filter_upwards [h,g] with n hf hg
  rw [pow_add,mul_mul_mul_comm]
  exact (hf.raise (dvd_mul_right ..)).add (hg.raise (dvd_mul_left ..))

theorem Moderate.mul (hf : Moderate D f) (hg : Moderate D g) : Moderate D (fun n => f n * g n) := by
  obtain ⟨c,r,hc,h⟩ := hf
  obtain ⟨d,s,hd,g⟩ := hg
  refine ⟨c*d,r+s,mul_pos hc hd,?_⟩
  filter_upwards [h,g] with n hf hg
  rw [pow_add,mul_mul_mul_comm]
  exact hf.mul hg

theorem Moderate.eval {y : ℕ → ι → ℝ} (hy : ∀ i, Moderate D (fun n => y n i))
    (p : MvPolynomial ι ℚ) : Moderate D (fun n => aeval (y n) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [aeval_C] using Moderate.const D a
  | add p q h g => simpa only [map_add] using h.add g
  | mul_X p i h => simpa only [map_mul,aeval_X] using h.mul (hy i)

end QGCT.Lacunary
