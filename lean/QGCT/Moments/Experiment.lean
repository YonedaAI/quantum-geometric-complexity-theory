module

public import QGCT.Moments.Probe
public import QGCT.Transfer.Phase

/-!
# One finite experiment for a moment comparison

Draw one input translation and 2k positions in the probe list. The
flag accepts if the number of disagreements is even. Only the given
labels on the probe list enter the experiment. The target table is
never read at a translated position to determine those labels.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Cslib
open QGCT.Masking

namespace QGCT.Moments

variable {n m k : ℕ}

abbrev Trials (n m d : ℕ) := BitString n × (Fin d → Fin m)

theorem trials_card (n m d : ℕ) : Fintype.card (Trials n m d) = 2^n*m^d := by
  simp [Trials, Fintype.card_prod]

theorem trials_nonempty (n d : ℕ) (hm : 0 < m) : Nonempty (Trials n m d) :=
  ⟨fun _ => false,fun _ => ⟨0,hm⟩⟩

structure Probe (n m : ℕ) where
  row : Fin m → BitString n
  label : Fin m → Bool

def labelled (f : BooleanFunction n) (z : Fin m → BitString n) : Probe n m :=
  ⟨z,f ∘ z⟩

namespace Probe

variable (D : Probe n m) (g : BooleanFunction n)

def tone {d : ℕ} (x : Trials n m d) : ℝ :=
  ∏ i, sign (D.label (x.2 i)) * sign (g (shift x.1 (D.row (x.2 i))))

theorem tone_abs {d : ℕ} (x : Trials n m d) : |D.tone g x| = 1 := by
  simp [tone,Finset.abs_prod,abs_mul,sign_abs]

def evenFlag (k : ℕ) (x : Trials n m (2*k)) : Bool := decide (D.tone g x = 1)

theorem tone_flag (x : Trials n m (2*k)) :
    (if D.evenFlag g k x then (-1 : ℂ) else 1) = -(D.tone g x : ℂ) := by
  rcases eq_or_eq_neg_of_abs_eq (show |D.tone g x| = |(1:ℝ)| by rw [D.tone_abs, abs_one]) with h|h
  · simp [evenFlag,h]
  · norm_num [evenFlag,h]

def gain (k : ℕ) : ℝ := ∑ x : Trials n m (2*k), D.tone g x

theorem gain_power (d : ℕ) (a : BitString n) :
    ∑ v : Fin d → Fin m, D.tone g (a,v) =
    (∑ t, sign (D.label t) * sign (g (shift a (D.row t))))^d := by
  have he := Fintype.prod_sum (fun (_ : Fin d) (t : Fin m) =>
      sign (D.label t) * sign (g (shift a (D.row t))))
  simpa only [prod_const,card_univ,Fintype.card_fin,tone] using he.symm

theorem gain_expansion :
    D.gain g k = ∑ a, (∑ t, sign (D.label t) * sign (g (shift a (D.row t))))^(2*k) := by
  rw [gain, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => D.gain_power g _ _

theorem gain_nonneg : 0 ≤ D.gain g k := by
  rw [D.gain_expansion]
  exact sum_nonneg fun _ _ => (even_two_mul k).pow_nonneg _

theorem gain_trace :
    (Phase.matrix (D.evenFlag g k)).trace = -(D.gain g k : ℂ) := by
  rw [Phase.matrix,Matrix.trace_diagonal,gain,Complex.ofReal_sum,← sum_neg_distrib]
  exact sum_congr rfl fun x _ => D.tone_flag g x

theorem gain_identity :
    2 * (Phase.count (D.evenFlag g k):ℝ) = (2:ℝ)^n * m^(2*k) + D.gain g k := by
  have h := congrArg Complex.re (D.gain_trace g (k := k))
  rw [Phase.trace_eq,Complex.sub_re,Complex.natCast_re,trials_card] at h
  simp at h
  linarith

theorem flag_positive (hm : 0 < m) : 0 < Phase.count (D.evenFlag g k) := by
  have h : 0 < 2 * (Phase.count (D.evenFlag g k):ℝ) := by
    rw [D.gain_identity]
    exact add_pos_of_pos_of_nonneg (by positivity) (D.gain_nonneg g)
  exact Nat.cast_pos (α := ℝ) |>.mp (by linarith)

theorem born_bias (hm : 0 < m) :
    ((2:ℝ)^n * m^(2*k)) * (2*Phase.born (D.evenFlag g k)-1) = D.gain g k := by
  let _ := trials_nonempty n (2*k) hm
  have h := Phase.born_mass (D.evenFlag g k)
  rw [trials_card] at h
  push_cast at h
  linarith only [h,D.gain_identity g (k := k)]

/-- Target-independent response threshold. -/
def Below (k : ℕ) : Prop := 2*D.gain g k < (m:ℝ)^(2*k)

theorem below_born (hm : 0 < m) :
    D.Below g k ↔ 2*(2:ℝ)^n*(2*Phase.born (D.evenFlag g k)-1) < 1 := by
  conv_rhs => rw [← mul_lt_mul_iff_left₀ (show (0:ℝ) < (m:ℝ)^(2*k) by positivity)]
  unfold Below
  have h := D.born_bias g (k := k) hm
  constructor <;> intro h' <;> linarith only [h,h']

/-- The cutoff is the least integral rank of a failing comparison.
A unit tag on the diagonal tensor makes its rank positive. -/
def cutoff (n m k : ℕ) := ((2*2^n+1)*m^(2*k)+3)/4+1

def level (k : ℕ) := (Phase.pointed (D.evenFlag g k)).rank

theorem level_eq : D.level g k = Phase.count (D.evenFlag g k) + 1 := Phase.rank_pointed _

theorem level_ge_two (hm : 0 < m) : 2 ≤ D.level g k := by
  rw [D.level_eq]
  exact Nat.succ_le_succ (D.flag_positive g hm)

theorem below_rank : D.Below g k ↔ D.level g k < cutoff n m k := by
  have he : D.Below g k ↔ 4*Phase.count (D.evenFlag g k) < (2*2^n+1)*m^(2*k) := by
    have ha : D.Below g k ↔
        (4:ℝ)*Phase.count (D.evenFlag g k) < (2*2^n+1)*(m:ℝ)^(2*k) := by
      unfold Below
      constructor <;> intro h <;> linarith only [h,D.gain_identity g (k := k)]
    exact ha.trans (by norm_cast)
  rw [he,D.level_eq,cutoff]
  omega

end Probe

theorem labelled_gain (f g : BooleanFunction n) (z : Fin m → BitString n) :
    (labelled f z).gain g k = response k f z g := by
  rw [Probe.gain_expansion]
  rfl

theorem labelled_high (f : BooleanFunction n) (z : Fin m → BitString n) :
    ¬ (labelled f z).Below f k := by
  rw [Probe.Below,labelled_gain]
  have h := response_self (k := k) f z
  linarith only [h, response_nonneg (k := k) f z f]

end QGCT.Moments
