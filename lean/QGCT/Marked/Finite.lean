module

public import QGCT.Circle.Exact

/-!
# Finite mixtures and the optimal dimension of one atom
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


open QGCT.Spectral Filter

variable {r L : ℕ} {p a : Fin r → ℝ}

def extend (x : Fin r → ℝ) (j : ℕ) : ℝ := if hj : j < r then x ⟨j,hj⟩ else 0

theorem finite_sum (x : Fin r → ℝ) : HasSum (extend x) (∑ i, x i) := by
  have he : (∑ i, x i) = ∑ j ∈ range r, extend x j := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => by simp [extend]
  rw [he]
  exact hasSum_sum_of_ne_finset_zero (fun i hi => by simp [extend,mt mem_range.mpr hi])

theorem finite_moment (p a : Fin r → ℝ) (t : ℕ) :
    moment (extend p) (extend a) t = ∑ j, p j * a j ^ t := by
  apply HasSum.tsum_eq
  refine (finite_sum (fun j => p j * a j ^ t)).congr_fun fun i => ?_
  by_cases hi : i < r <;> simp [extend,hi]

theorem finite_data (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i < 1) :
    Data (extend p) (extend a) ∧ ∀ i, extend a i < 1 := by
  have hh (i) : extend a i < 1 := by
    unfold extend
    split
    · exact ha' _
    · exact zero_lt_one
  refine ⟨⟨fun i => ?_,(finite_sum p).summable,fun i => ?_,fun i => (hh i).le⟩,hh⟩
  · unfold extend
    split
    · exact hp _
    · exact le_rfl
  · unfold extend
    split
    · exact ha _
    · exact le_rfl

def dimensions (m : ℕ → ℝ) (L : ℕ) : Set ℕ :=
  { d | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (U : Matrix W W ℂ) (v : W → ℂ),
    Fintype.card W = d ∧ Matches U v m L ∧ ∃ q : ℕ, 0 < q ∧ U ^ q = 1 }

theorem finite_clock (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i < 1)
    (hs : ∑ i, p i = 1) (hL : 0 < L) :
    2*L ∈ dimensions (fun t => ∑ i, p i * a i ^ t) L := by
  obtain ⟨hd,hl⟩ := finite_data hp ha ha'
  have hn : 0 < 2*L := by omega
  refine ⟨Modes (2*L),inferInstance,inferInstance,clock (2*L),state (extend p) (extend a) L,
    size hn,?_,2*L,hn,returns hn⟩
  rw [← funext (finite_moment p a)]
  exact realizes hd hl (hs ▸ finite_sum p) hL

theorem one_data {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    ∃ p a : ℕ → ℝ, Data p a ∧ (∀ i, a i < 1) ∧ HasSum p 1 ∧
      moment p a = (fun t => x^t) := by
  let p := fun _ : Fin 1 => (1:ℝ)
  let a := fun _ : Fin 1 => x
  obtain ⟨hd,hl⟩ := finite_data (p := p) (a := a) (fun _ => zero_le_one) (fun _ => hx)
    (fun _ => hx')
  exact ⟨_,_,hd,hl,by simpa [p] using finite_sum p,funext fun t => by simp [finite_moment,p,a]⟩

theorem least_single {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    ∀ᶠ L : ℕ in atTop, IsLeast (dimensions (fun t => x^t) L) (2*L) := by
  have hn : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hr : ‖(x : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_pos hx] using hx'
  filter_upwards [Circle.exact_rate hn hr,eventually_gt_atTop 0] with L he hL
  constructor
  · simpa using finite_clock (p := fun _ : Fin 1 => 1) (a := fun _ => x)
      (fun _ => zero_le_one) (fun _ => hx.le) (fun _ => hx') (by simp) hL
  · rintro _ ⟨W,hw,hd,U,v,rfl,hv,q,hq,hu⟩
    exact he hv hq hu (fun _ _ => Complex.ofReal_pow _ _)

end QGCT.Marked
