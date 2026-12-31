module

public import QGCT.Quantum.SatFlowBinary

/-!
# Joint conditional information of a finite signal transcript
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open Real

variable {I K : Type} {V W : Finset I} {θ : I → K}

def level (θ : I → K) (V : Finset I) (x : I) := V.filter fun y => θ y = θ x

def info (θ : I → K) (V : Finset I) : ℝ :=
  (V.card * log V.card - ∑ x ∈ V, log (level θ V x).card) / log 2

lemma level_pos (θ : I → K) {x : I} (hx : x ∈ V) : 0 < (level θ V x).card :=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩

lemma info_nonneg (θ : I → K) (V : Finset I) : 0 ≤ info θ V := by
  apply div_nonneg _ (log_nonneg (by norm_num))
  apply sub_nonneg.mpr
  have he : V.card * log V.card = ∑ _ ∈ V, log V.card := by simp
  rw [he]
  exact sum_le_sum fun x hx => log_le_log
    (by exact_mod_cast level_pos θ hx) (by exact_mod_cast card_le_card (filter_subset _ _))

lemma info_zero (h : ∀ x ∈ V, ∀ y ∈ V, θ x = θ y) : info θ V = 0 := by
  have he (x) (hx : x ∈ V) : level θ V x = V :=
    filter_true_of_mem fun y hy => h y hy x hx
  have hs : (∑ x ∈ V, log (level θ V x).card) = ∑ _ ∈ V, log V.card :=
    sum_congr rfl fun x hx => by rw [he x hx]
  simp [info,hs]

lemma split_log (a b : ℕ) :
    splitInfo a b = (((a+b:ℕ):ℝ)*log (a+b:ℕ) - a*log a - b*log b) / log 2 := by
  by_cases ha : a = 0
  · simp [ha,splitInfo]
  by_cases hb : b = 0
  · simp [hb,splitInfo,ha]
  have e : 1 - (a:ℝ)/(a+b:ℕ) = (b:ℝ)/(a+b:ℕ) := by
    push_cast
    field_simp
    ring
  rw [splitInfo,binEntropy_eq_negMulLog_add_negMulLog_one_sub,e]
  simp only [negMulLog_def]
  rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)]
  push_cast
  field_simp
  ring

lemma info_split [DecidableEq I] (hd : Disjoint V W) (h : ∀ x ∈ V, ∀ y ∈ W, θ x ≠ θ y) :
    info θ (V ∪ W) = info θ V + info θ W + splitInfo V.card W.card := by
  have hv (x) (hx : x ∈ V) : level θ (V ∪ W) x = level θ V x := by
    ext y
    simp only [level,mem_filter,mem_union]
    exact ⟨fun ⟨e,f⟩ => ⟨e.resolve_right fun hy => h x hx y hy f.symm,f⟩,
      fun ⟨e,f⟩ => ⟨.inl e,f⟩⟩
  have hw (x) (hx : x ∈ W) : level θ (V ∪ W) x = level θ W x := by
    ext y
    simp only [level,mem_filter,mem_union]
    exact ⟨fun ⟨e,f⟩ => ⟨e.resolve_left fun hy => h y hy x hx f,f⟩,
      fun ⟨e,f⟩ => ⟨.inr e,f⟩⟩
  unfold info
  rw [card_union_of_disjoint hd,sum_union hd,split_log,
    sum_congr rfl (fun x hx => congrArg (fun U : Finset I => log U.card) (hv x hx)),
    sum_congr rfl (fun x hx => congrArg (fun U : Finset I => log U.card) (hw x hx))]
  ring

/-- Joint Shannon information, in bits, of a transcript of a uniform
input. The level size is its multiplicity under the uniform law. -/
def entropy (θ : BitString n → K) := info θ univ / 2^n

lemma entropy_eq (θ : BitString n → K) :
    entropy θ = (∑ x, log ((2:ℝ)^n / (level θ univ x).card)) /
      ((2:ℝ)^n * log 2) := by
  have hl (x : BitString n) : log ((2:ℝ)^n/(level θ univ x).card) =
      log ((2:ℝ)^n) - log (level θ univ x).card :=
    log_div (by positivity) (by exact_mod_cast (level_pos θ (mem_univ x)).ne')
  simp_rw [hl]
  rw [entropy,info,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    SatTrace.words,Nat.cast_pow,Nat.cast_ofNat]
  ring

end QGCT.Quantum.SatFlow
