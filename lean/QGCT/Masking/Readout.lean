module

public import QGCT.Masking.RecoveryDegree

/-!
# Polynomial readouts on one weight slice

Readout data may be indexed by an arbitrary type. Constants, sums,
products, linear changes of the measured coordinates and passage to
complements suffice for the degree computations.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open MvPolynomial

namespace Recovery

variable {n t u d e : ℕ} {ι σ : Type*}

def Readout (M : BooleanFunction n → ι → ℝ) (t d : ℕ) (F : BooleanFunction n → ℝ) : Prop :=
  ∃ P : MvPolynomial ι ℝ, P.totalDegree ≤ d ∧
    ∀ f : BooleanFunction n, Phase.count f = t → eval (M f) P = F f

def Exact (M : BooleanFunction n → ι → ℝ) (t d : ℕ) : Prop :=
  ∀ x, Readout M t d (fun f => sign (centered f x))

def StrictSign (M : BooleanFunction n → ι → ℝ) (t d : ℕ) : Prop :=
  ∀ x, ∃ P : MvPolynomial ι ℝ, P.totalDegree ≤ d ∧
    ∀ f : BooleanFunction n, Phase.count f = t → 0 < eval (M f) P * sign (centered f x)

variable {M : BooleanFunction n → ι → ℝ} {F G : BooleanFunction n → ℝ}

theorem Exact.strictSign (h : Exact M t d) : StrictSign M t d := by
  intro x
  obtain ⟨P,hp,he⟩ := h x
  refine ⟨P,hp,fun f hf => ?_⟩
  rw [he f hf]
  dsimp only
  cases centered f x <;> norm_num [sign]

theorem Readout.const (c : ℝ) : Readout M t d (fun _ => c) :=
  ⟨C c,by simp,fun _ _ => eval_C _⟩

theorem Readout.coord (i : ι) : Readout M t 1 (fun f => M f i) :=
  ⟨X i,(totalDegree_X i).le,fun _ _ => eval_X _⟩

theorem Readout.congr (h : Readout M t d F) (he : ∀ f, Phase.count f = t → F f = G f) :
    Readout M t d G := by
  obtain ⟨P,hp,hP⟩ := h
  exact ⟨P,hp,fun f hf => (hP f hf).trans (he f hf)⟩

theorem Readout.mul (h : Readout M t d F) (h' : Readout M t e G) :
    Readout M t (d+e) (fun f => F f * G f) := by
  obtain ⟨P,hp,hP⟩ := h
  obtain ⟨Q,hq,hQ⟩ := h'
  refine ⟨P*Q,(totalDegree_mul _ _).trans (Nat.add_le_add hp hq),fun f hf => ?_⟩
  rw [map_mul,hP f hf,hQ f hf]

theorem Readout.scale (c : ℝ) (h : Readout M t d F) : Readout M t d (fun f => c * F f) := by
  simpa only [zero_add] using (Readout.const (d := 0) c).mul h

theorem Readout.sub (h : Readout M t d F) (h' : Readout M t d G) :
    Readout M t d (fun f => F f - G f) := by
  obtain ⟨P,hp,hP⟩ := h
  obtain ⟨Q,hq,hQ⟩ := h'
  refine ⟨P-Q,(totalDegree_sub _ _).trans (max_le hp hq),fun f hf => ?_⟩
  rw [map_sub,hP f hf,hQ f hf]

theorem Readout.sum (S : Finset σ) (F : σ → BooleanFunction n → ℝ)
    (h : ∀ i ∈ S, Readout M t d (F i)) : Readout M t d (fun f => ∑ i ∈ S, F i f) := by
  classical
  choose P hp he using h
  refine ⟨∑ i : S, P i i.property,totalDegree_finsetSum_le fun i _ => hp i i.property,?_⟩
  intro f hf
  dsimp only
  rw [map_sum]
  conv_rhs => rw [← sum_coe_sort]
  exact sum_congr rfl fun i _ => he i i.property f hf

theorem Readout.change {N : BooleanFunction n → σ → ℝ} (h : Readout M t d F)
    (hc : ∀ i, Readout N t 1 (fun f => M f i)) : Readout N t d F := by
  choose Q hq he using hc
  obtain ⟨P,hp,hP⟩ := h
  refine ⟨P.eval₂ C Q,(substitution_degree _ _ hq).trans (by simpa using hp),?_⟩
  intro f hf
  have hh : eval (N f) ∘ Q = M f := funext fun i => he i f hf
  rw [← eval_assoc,hh,hP _ hf]

theorem Exact.change {N : BooleanFunction n → σ → ℝ} (h : Exact M t d)
    (hc : ∀ i, Readout N t 1 (fun f => M f i)) : Exact N t d :=
  fun x => (h x).change hc

theorem StrictSign.change {N : BooleanFunction n → σ → ℝ} (h : StrictSign M t d)
    (hc : ∀ i, Readout N t 1 (fun f => M f i)) : StrictSign N t d := by
  intro x
  obtain ⟨P,hp,hP⟩ := h x
  obtain ⟨Q,hq,hQ⟩ := Readout.change
    (F := fun f => eval (M f) P) ⟨P,hp,fun _ _ => rfl⟩ hc
  exact ⟨Q,hq,fun f hf => by rw [hQ _ hf]; exact hP _ hf⟩

theorem Exact.of_complement {c : ι → ℝ} (h : Exact M u d) (ht : t + u = 2^n)
    (hc : ∀ f i, M (complement f) i = c i * M f i) : Exact M t d := by
  intro x
  obtain ⟨P,hp,he⟩ := h (shift (fullCenter n) x)
  have hh : Readout (fun f => M (complement f)) t d (fun f => sign (centered f x)) := by
    refine ⟨-P,by rwa [totalDegree_neg],?_⟩
    intro f hf
    have hh := he (complement f) (by rw [complement_count];omega)
    dsimp only at hh ⊢
    rw [centered_complement] at hh
    rw [map_neg,hh]
    cases centered f x <;> simp [sign]
  exact hh.change fun i => ((Readout.coord i).scale (c i)).congr fun f _ => (hc f i).symm

theorem StrictSign.of_complement {c : ι → ℝ} (h : StrictSign M u d) (ht : t + u = 2^n)
    (hc : ∀ f i, M (complement f) i = c i * M f i) : StrictSign M t d := by
  have hh : StrictSign (fun f => M (complement f)) t d := by
    intro x
    obtain ⟨P,hp,he⟩ := h (shift (fullCenter n) x)
    refine ⟨-P,by rwa [totalDegree_neg],?_⟩
    intro f hf
    have hh := he (complement f) (by rw [complement_count];omega)
    rw [centered_complement] at hh
    rw [map_neg]
    cases hx : centered f x <;> simp [hx,sign] at hh ⊢ <;> exact hh
  exact hh.change fun i => ((Readout.coord i).scale (c i)).congr fun f _ => (hc f i).symm

end Recovery

end QGCT.Masking
