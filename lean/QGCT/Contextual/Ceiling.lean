module

public import QGCT.Contextual.ParityLoss
public import QGCT.Contextual.Greedy

/-!
# Linear ceiling for approximately multiplicative projective prices

No joint diagonalization or dimension bound is assumed. For strict
half defect all global price axioms follow from the local rank charges.
At equality the conclusion holds if submodularity is supplied.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Contextual

variable {n d b : ℕ} {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [FiniteDimensional 𝕜 H] {δ : ℝ} {L : ProjectiveLift (BooleanFunction n) 𝕜 H δ}
    {p : SubmodPrice n b}

def residualBound (b : ℕ) := 2000*(overhead 24 * b)

def bound (n b : ℕ) := 2304*(b + n*(residualBound b + 4*b))

theorem post_nonempty (z : BitString n → BitString d) : (post z).Nonempty :=
  ⟨_, fun _ => false, rfl⟩

theorem Realizes.stationary (h : Realizes L p) (hd : δ ≤ 1/2)
    {T : Pool n} {z : BitString n → BitString d} (hs : p.Stationary (post z) T) :
    p.radius (post z) T ≤ residualBound b := by
  obtain ⟨v,hv,hl,-⟩ := hs.greedy (post_nonempty z) (le_refl 24)
  let y : BitString n → Labels := fun x i => v i x
  have hc : post y ⊆ post z := post_closed (fun i => hv (Set.mem_range_self i))
  have hm := h.parity_loss hd T y (r := p.radius (post z) T)
    (fun _ hf => p.le_radius _ _ (hc hf))
  change 2*p.gain T (Set.range v) ≤ _ at hm
  unfold residualBound
  omega

variable (p)

theorem empty_radius (z : BitString n → BitString 0) (T : Pool n) :
    p.radius (post z) T ≤ b := by
  apply p.radius_le
  rintro _ ⟨f,rfl⟩
  have he : f ∘ z = fun _ => f (blank 0) :=
    funext fun _ => congrArg f (Subsingleton.elim _ _)
  simp only [he]
  exact p.gain_const _ _

theorem radius_step (z : BitString n → BitString (d+1))
    (h : wire z 0 ∈ inputs n) (T : Pool n) :
    p.radius (post z) T ≤ 2*p.radius (post (Fin.tail ∘ z)) T + 4*b := by
  obtain ⟨j,hj⟩ := h
  apply p.radius_le
  rintro _ ⟨f,rfl⟩
  let g (c : Bool) := fun x => f (Fin.cons c (Fin.tail (z x)))
  have hg (c) : p.singleGain T (g c) ≤ p.radius (post (Fin.tail ∘ z)) T :=
    p.le_radius _ _ ⟨fun y => f (Fin.cons c y),rfl⟩
  have he : f ∘ z = fun x => if x j then g true x else g false x := by
    funext x
    have hx : x j = z x 0 := congrFun hj x
    have ht := Fin.cons_self_tail (z x)
    unfold g
    rw [hx]
    cases hh : z x 0 <;> rw [hh] at ht <;> simp [ht]
  simp only [he]
  exact (p.gain_mux T j _ _).trans (by have := hg true; have := hg false; omega)

variable {p}

theorem Realizes.condition (h : Realizes L p) (hd : δ ≤ 1/2)
    (z : BitString n → BitString d) (hz : ∀ i, wire z i ∈ inputs n) :
    ∃ T, p.objective (post z) T ≤ bound d b ∧ p.Stationary (post z) T := by
  induction d with
  | zero =>
    obtain ⟨T,hT,hmin⟩ := p.minimize (post z) ∅
    have hp : p.value ∅ = 0 := Nat.eq_zero_of_le_zero
      ((p.mono (Set.empty_subset _)).trans p.free.le)
    refine ⟨T,hT.trans ?_,hmin⟩
    simp only [SubmodPrice.objective, hp, zero_add, bound, zero_mul, add_zero]
    exact Nat.mul_le_mul_left _ (empty_radius p z ∅)
  | succ d ih =>
    let u : BitString n → BitString d := fun x i => z x i.succ
    obtain ⟨T,hT,hmin⟩ := ih u (fun i => hz i.succ)
    obtain ⟨U,hU,hm⟩ := p.minimize (post z) T
    refine ⟨U,hU.trans ?_,hm⟩
    have hr := h.stationary hd hmin
    have hu : p.radius (post z) T ≤ 2*p.radius (post u) T + 4*b := radius_step p z (hz 0) T
    unfold SubmodPrice.objective at hT ⊢
    unfold bound at hT ⊢
    rw [Nat.succ_mul]
    linarith only [hT,hr,hu]

/-- One common background leaves a bounded marginal price for every possible output. -/
theorem Realizes.background (h : Realizes L p) (hd : δ ≤ 1/2) :
    ∃ T : Pool n, p.value T ≤ bound n b ∧
      ∀ f : BooleanFunction n, p.singleGain T f ≤ residualBound b := by
  obtain ⟨T,hT,hmin⟩ := h.condition hd (id : BitString n → BitString n)
    (fun i => ⟨i,rfl⟩)
  have hv := h.stationary hd hmin
  refine ⟨T,(Nat.le_add_right _ _).trans hT,fun f => ?_⟩
  exact (p.le_radius _ _ (show f ∈ post (id : BitString n → BitString n) from ⟨f,rfl⟩)).trans hv

theorem Realizes.ceiling (h : Realizes L p) (hd : δ ≤ 1/2) (f : BooleanFunction n) :
    p.value {f} ≤ bound n b := by
  obtain ⟨T,hT,-⟩ := h.condition hd (id : BitString n → BitString n) (fun i => ⟨i,rfl⟩)
  have hl := p.le_radius _ T (show f ∈ post (id : BitString n → BitString n) from ⟨f,rfl⟩)
  have hm := p.mono (Set.singleton_subset_iff.mpr (Set.mem_insert f T))
  have he := p.gain_insert T f
  unfold SubmodPrice.objective at hT
  omega

/-- A purely local criterion using only the rank at the inputs and
the loss when adjoining each gate to its arguments. -/
theorem local_ceiling (L : ProjectiveLift (BooleanFunction n) 𝕜 H δ)
    (hd : δ < 1/2) (hf : L.charge (inputs n) = 0)
    (hs : ∀ (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n),
      L.charge (insert (applyGate o v) (Set.range v)) ≤ L.charge (Set.range v) + b)
    (f : BooleanFunction n) : L.charge {f} ≤ bound n b := by
  have hr : Realizes L (L.toSubmodPrice hd hf hs) := L.charge_eq (by linarith)
  exact hr.ceiling hd.le f

end QGCT.Contextual
