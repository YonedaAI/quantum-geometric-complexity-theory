module

public import QGCT.Quantum.SatEntropyPlacement

/-!
# Unconditional square-root corrections for circuits missing enough inputs

A single unread interior sign is enough to get a subfamily of
incomparable erroneous unit inputs. No source hardness theorem is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Function Asymptotics
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open QGCT.Quantum.SatRoute QGCT.Quantum.SatRobust
open scoped Classical

namespace QGCT.Quantum.SatEntropy

variable {d L M n i j k p q a b m r : ℕ} {F G : CNF ℕ}
variable {σ : Signature} {B : Interpretation σ Bool} {C : Circuit σ L 1}

lemma exact_layout {P Q : ℕ} (hm : 2048*k^2+2094*k+217 ≤ P) (hs : 2048*k+225 ≤ Q) :
    ∃ d p a m b r : ℕ, 256*k < d ∧ 256*k < p ∧ p ≠ d ∧
      P+Q+22+18*k ≤ 462+(256*k^2+8*k+d+p)*8 ∧
      (∀ z : Label k d, (encCNF (assembly a m z)).length = P) ∧
      (∀ u : Key p, (encCNF (lone b r u)).length = Q) := by
  let d := (P-(2048*k^2+46*k)-209)/8
  let p₀ := (Q-209)/8
  let p := if p₀=d then p₀-1 else p₀
  obtain ⟨a,m,ha⟩ := available
    (show 190 ≤ P-(2048*k^2+46*k+(8*d+19)) by unfold d;omega)
  obtain ⟨b,r,hb⟩ := available
    (show 190 ≤ Q-(8*p+19) by unfold p p₀;split <;> omega)
  refine ⟨d,p,a,m,b,r,?_,?_,?_,?_,?_,?_⟩
  · unfold d
    omega
  · unfold p p₀
    split <;> omega
  · unfold p p₀
    split <;> omega
  · unfold p p₀ d
    split <;> omega
  · intro z
    rw [assembly_cost,ha]
    omega
  intro u
  rw [lone_cost,hb]
  have hp : 8*p + 19 ≤ Q := by unfold p p₀;split <;> omega
  omega

/-- Each pair raises the lower bound on log₂ width by 9/4 bits.
The two constraints on their number are the space needed by the larger
block and the number of inputs the circuit may read. -/
theorem error_budget (hf : C.FanInAtMost 2)
    (hL : 4096*k^2+4188*k+456 ≤ L) (hs : C.size + 4096*k + 474 ≤ L)
    (B : Interpretation σ Bool) :
    ∃ q : ℕ, L+18*k ≤ 462+8*q ∧ 2^q ≤ errorWidth C B := by
  obtain ⟨P,Q,hp,hq,he,hu⟩ := missing_sign (n:=2048*k+225) hf (by
    rw [show C.size + 2*(2048*k+225)+24 = C.size + 4096*k + 474 by ring]
    exact hs)
  have h (A D : ℕ) (hm : D ≤ A) (hc : 2048*k+225 ≤ D)
      (h : L=A+22+D)
      (hh : (∀ i ∈ C.inputSupport, i.val ≠ A+7) ∨ (∀ i ∈ C.inputSupport, i.val ≠ D+7)) :
      ∃ q : ℕ, L+18*k ≤ 462+8*q ∧ 2^q ≤ errorWidth C B := by
    obtain ⟨d,p,a,m,b,r,hd,hp,hn,ht,ha,hb⟩ := exact_layout
      (show 2048*k^2+2094*k+217 ≤ A by omega) hc
    have hl := oriented_error hd hp hn h ha hb hh B
    exact ⟨256*k^2+8*k+d+p,by omega,hl⟩
  rcases le_total Q P with hm|hm
  · exact h P Q hm hq he (.inl hu)
  exact h Q P hm hp (by omega) (.inr hu)


/-- A finite bound without a hardness hypothesis. One missing sign
in the interior forces exponentially many errors with incomparable
supports, including a positive square-root correction. -/
theorem error_correction (hf : C.FanInAtMost 2) (hL : 4096 ≤ L)
    (hs : C.size + 64*Nat.sqrt L ≤ L) (hl : errorWidth C B ≤ n) (hu : n ≤ count L) :
    L/8 + (9/256)*Real.sqrt L - 63 ≤ Real.logb 2 n ∧
    Real.logb 2 n ≤ L/8 + (1+2*Real.sqrt (L/8)) / Real.log 2 := by
  let k := Nat.sqrt L / 64 - 1
  have hk : Nat.sqrt L / 64 = k+1 := by
    have hh : 64 ≤ Nat.sqrt L := Nat.le_sqrt.mpr hL
    unfold k
    omega
  have hm : 4096*k^2+4188*k+456 ≤ L := by
    have hv : 64*(k+1) ≤ Nat.sqrt L := by omega
    nlinarith only [Nat.sqrt_le L, Nat.mul_le_mul hv hv]
  have hb : C.size+4096*k+474 ≤ L := by omega
  obtain ⟨q,hq,hv⟩ := error_budget hf hm hb B
  have he : (2:ℝ)^q ≤ n := by exact_mod_cast hv.trans hl
  have hp : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) he
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) he
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at hh
  have hc : (L:ℝ)+18*k ≤ 462+8*q := by exact_mod_cast hq
  have ht : Real.sqrt L < (Nat.sqrt L : ℝ)+1 := by
    rw [Real.sqrt_lt' (by positivity),sq]
    exact_mod_cast Nat.lt_succ_sqrt L
  have hd : (Nat.sqrt L : ℝ)+1 ≤ 64*(k:ℝ)+128 := by
    exact_mod_cast (by omega : Nat.sqrt L+1 ≤ 64*k+128)
  constructor
  · linarith only [hh,hc,ht,hd]
  refine (Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hp
    (Nat.cast_le.mpr hu)).trans ?_
  exact (correction (by omega) ((maximum_le L).trans (yes_le L)) le_rfl).2


variable {sig : ℕ → Signature}

/-- The same order of growth as the full support universe, for
both the width and the number of distinct supports among mistakes. -/
theorem error_order (B : ∀ L, Interpretation (sig L) Bool)
    (C : ∀ L, Circuit (sig L) L 1)
    (hf : ∀ᶠ L in atTop, (C L).FanInAtMost 2)
    (hz : ∀ᶠ L in atTop, (C L).size + 64*Nat.sqrt L ≤ L)
    (f : ℕ → ℕ) (hl : ∀ L, errorWidth (C L) (B L) ≤ f L) (hu : ∀ L, f L ≤ count L) :
    (fun L : ℕ => Real.logb 2 (f L) - L/8) =Θ[atTop] (fun L => Real.sqrt L) := by
  have ht : Tendsto (fun L : ℕ => Real.sqrt L) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h : ∀ᶠ L : ℕ in atTop,
      (9/512)*Real.sqrt L ≤ Real.logb 2 (f L)-L/8 ∧
      Real.logb 2 (f L)-L/8 ≤ (3/Real.log 2)*Real.sqrt L := by
    filter_upwards [hf,hz,eventually_ge_atTop 4096,ht.eventually (eventually_ge_atTop 3584)]
      with L hn hb hL hs
    obtain ⟨he,hp⟩ := error_correction hn hL hb (hl L) (hu L)
    refine ⟨by linarith only [hs,he],?_⟩
    have hh : Real.sqrt (L/8) ≤ Real.sqrt L :=
      Real.sqrt_le_sqrt (by linarith only [Nat.cast_nonneg (α:=ℝ) L])
    have hm := Real.log_pos (by norm_num : (1:ℝ) < 2)
    rw [div_mul_eq_mul_div]
    refine (sub_le_iff_le_add.mpr (hp.trans (le_of_eq (add_comm _ _)))).trans ?_
    apply div_le_div_of_nonneg_right _ hm.le
    linarith only [hh,hs]
  constructor
  · apply IsBigO.of_bound (3/Real.log 2)
    filter_upwards [h] with L he
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (le_trans (by positivity) he.1)]
    exact he.2
  apply IsBigO.of_bound (512/9)
  filter_upwards [h] with L he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (le_trans (by positivity) he.1)]
  linarith only [he.1]


lemma slack {c : ℝ} (hc : c < 1) (C : ∀ L, Circuit (sig L) L 1)
    (hs : ∀ᶠ L in atTop, ((C L).size : ℝ) ≤ c * L) :
    ∀ᶠ L in atTop, (C L).size + 64*Nat.sqrt L ≤ L := by
  have ht : Tendsto (fun L : ℕ => (1-c)*Real.sqrt L) atTop atTop :=
    Tendsto.const_mul_atTop (sub_pos.mpr hc)
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hs,ht.eventually (eventually_ge_atTop 64)] with L he hh
  have hb := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg L)
  have ha : (Nat.sqrt L:ℝ) ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by positivity) (by positivity),sq]
    exact_mod_cast Nat.sqrt_le L
  rw [mul_assoc,Real.mul_self_sqrt (by positivity)] at hb
  exact_mod_cast (by linarith only [hb,he,ha] :
    ((C L).size:ℝ)+64*(Nat.sqrt L:ℝ) ≤ L)

theorem small_errors {c : ℝ} (hc : c < 1)
    (B : ∀ L, Interpretation (sig L) Bool) (C : ∀ L, Circuit (sig L) L 1)
    (hf : ∀ᶠ L in atTop, (C L).FanInAtMost 2)
    (hs : ∀ᶠ L in atTop, ((C L).size : ℝ) ≤ c * L) :
    (fun L => Real.logb 2 (errorWidth (C L) (B L))-L/8) =Θ[atTop] (fun L => Real.sqrt L) ∧
    (fun L => Real.logb 2 (((wrong (C L) (B L)).image (@SatRobust.support L)).card)-L/8)
      =Θ[atTop] (fun L => Real.sqrt L) := by
  have ht := error_order B C hf (slack hc C hs)
  exact ⟨ht _ (fun _ => le_rfl) (fun L => (errorWidth_le _ _).trans (support_card_le _)),
    ht _ (fun _ => errorWidth_le _ _) (fun _ => support_card_le _)⟩

end QGCT.Quantum.SatEntropy
