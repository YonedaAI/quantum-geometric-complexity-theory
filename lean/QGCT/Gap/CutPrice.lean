module

public import QGCT.Gap.CutReserve

/-!
# Restriction and exact price transfer in integer units

One price on the smaller cube induces a price on the entire
larger cube, simultaneously for every output pool. The charge
equals one full gate budget per newly covered coordinate.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {m n : ℕ} {ρ : BitString m → BitString n}
  {S T : Pool n} {f g h : BooleanFunction n} {i j : Fin n}

variable {b c d : ℕ} {U : Pool m}

theorem run_units (p : SubmodPrice n b) (h : Run (rules n) {S} {T} c) :
    p.value T ≤ p.value S + c*b := by
  by_cases hb : 0 < b
  · have he := h.sound (score_feasible p hb)
    rw [load_single,load_single,score,score,div_le_iff₀ (Nat.cast_pos.mpr hb),add_mul,
      div_mul_cancel₀ _ (Nat.cast_pos.mpr hb).ne'] at he
    exact_mod_cast he
  have h₀ : b = 0 := by omega
  subst b
  have ht := p.value_le T
  rw [Nat.mul_zero] at ht
  omega

def restore (hρ : Simple ρ) (p : SubmodPrice m b) : SubmodPrice n b where
  value S := p.value (project ρ S) + (paid ρ S).card*b
  mono _ _ h := Nat.add_le_add (p.mono (project_mono _ h))
    (Nat.mul_le_mul_right _ (card_le_card (paid_mono _ h)))
  free := by
    simp only [paid_inputs,card_empty,Nat.zero_mul,Nat.add_zero]
    exact Nat.eq_zero_of_le_zero ((p.mono (project_inputs hρ)).trans p.free.le)
  submod S T := by
    have h₁ := p.mono (Set.subset_inter
      (project_mono ρ (Set.inter_subset_left (s := S) (t := T)))
      (project_mono ρ Set.inter_subset_right))
    have h₂ := p.submod (project ρ S) (project ρ T)
    rw [project_union]
    linarith only [h₁,h₂,Nat.mul_le_mul_right b (paid_square ρ S T)]
  step S o v hv := by
    obtain ⟨r,hr,he⟩ := gate_savings (w := fun _ => 1) (b := 1) ρ le_rfl le_rfl S o v hv
    rw [Nat.one_mul,Nat.one_mul] at he
    linarith only [run_units p hr,Nat.mul_le_mul_right b he]

theorem restore_value (hρ : Simple ρ) (p : SubmodPrice m b) (S : Pool n) :
    (restore hρ p).value S = p.value (project ρ S) + (paid ρ S).card*b := rfl

/-- Preserve all batch costs and both directions of every integral
price bound, up to a common per-copy cost. -/
structure Shift (U : Pool m) (S : Pool n) (d : ℕ) : Prop where
  reserve : ∀ R N, reserveCost S R N = reserveCost U R N + N*d
  forward : ∀ {b} (p : SubmodPrice m b), ∃ q : SubmodPrice n b, p.value U + d*b ≤ q.value S
  backward : ∀ {b} (q : SubmodPrice n b), ∃ p : SubmodPrice m b, q.value S ≤ p.value U + d*b

theorem shift_of_cut (hρ : Simple ρ) (hs : U ⊆ project ρ S) (hd : d ≤ (paid ρ S).card)
    (hu : ∀ R N, reserveCost S R N ≤ reserveCost U R N + N*d)
    (hp : ∀ {b} (q : SubmodPrice n b), ∃ p : SubmodPrice m b, q.value S ≤ p.value U + d*b) :
    Shift U S d := by
  refine ⟨fun R N => le_antisymm (hu R N) ?_,fun p => ⟨restore hρ p,?_⟩,hp⟩
  · exact (Nat.add_le_add (reserve_mono hs R N) (Nat.mul_le_mul_left _ hd)).trans
      (reserve_lower hρ S R N)
  exact Nat.add_le_add (p.mono hs) (Nat.mul_le_mul_right _ hd)

theorem Shift.refl (S : Pool n) : Shift S S 0 := by
  exact ⟨fun _ _ => by simp,fun p => ⟨p,by simp⟩,fun p => ⟨p,by simp⟩⟩

theorem Shift.trans {l : ℕ} {W : Pool l} (hu : Shift U S c) (hs : Shift S W d) :
    Shift U W (c+d) := by
  constructor
  · intro R N
    rw [hs.reserve,hu.reserve,Nat.mul_add,Nat.add_assoc]
  · intro b p
    obtain ⟨q,hq⟩ := hu.forward p
    obtain ⟨r,hr⟩ := hs.forward q
    exact ⟨r,by rw [Nat.add_mul]; omega⟩
  intro b r
  obtain ⟨q,hq⟩ := hs.backward r
  obtain ⟨p,hp⟩ := hu.backward q
  exact ⟨p,by rw [Nat.add_mul]; omega⟩

theorem Shift.batch (h : Shift U S d) (N : ℕ) : batchCost S N = batchCost U N + N*d := by
  simpa only [reserve_zero] using h.reserve 0 N

theorem Shift.ordinary (h : Shift U S d) : poolCost S = poolCost U + d := by
  simpa only [batchCost_one,Nat.one_mul] using h.batch 1

theorem Shift.price (h : Shift U S d) : maximumPrice S = maximumPrice U + d := by
  apply tendsto_nhds_unique (average_tendsto_price S)
  apply ((average_tendsto_price U).add
    (tendsto_const_nhds (x := (d:ℝ)))).congr'
  filter_upwards [Filter.eventually_gt_atTop 0] with N hn
  simp only [h.batch,Nat.cast_add,Nat.cast_mul,add_div,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn : (0:ℝ) < N).ne']

theorem Shift.saved (h : Shift U S d) (N : ℕ) :
    N*poolCost S - batchCost S N = N*poolCost U - batchCost U N := by
  rw [h.ordinary,h.batch,Nat.mul_add]
  omega

theorem Shift.period (h : Shift U S d) (N : ℕ) :
    (batchCost S N:ℝ) = N*maximumPrice S ↔ (batchCost U N:ℝ) = N*maximumPrice U := by
  rw [h.price,h.batch,Nat.cast_add,Nat.cast_mul,mul_add,add_left_inj]

theorem Shift.threshold (h : Shift U S d) (b a : ℕ) :
    (∃ q : SubmodPrice n b, a+d*b ≤ q.value S) ↔
      ∃ p : SubmodPrice m b, a ≤ p.value U := by
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨p,hp⟩ := h.backward q
    exact ⟨p,by omega⟩
  rintro ⟨p,hp⟩
  obtain ⟨q,hq⟩ := h.forward p
  exact ⟨q,by omega⟩

theorem Shift.budgets (h : Shift U S d) (hb : 0 < b) :
    (∃ q : SubmodPrice n b, (q.value S:ℝ)/b = maximumPrice S) ↔
      ∃ p : SubmodPrice m b, (p.value U:ℝ)/b = maximumPrice U := by
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨p,hp⟩ := h.backward q
    refine ⟨p,le_antisymm (price_le_maximum p hb U) ?_⟩
    rw [div_eq_iff (Nat.cast_pos.mpr hb).ne',h.price,add_mul] at hq
    rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
    linarith only [hq,show (q.value S:ℝ) ≤ p.value U + (d:ℝ)*b by exact_mod_cast hp]
  rintro ⟨p,hp⟩
  obtain ⟨q,hq⟩ := h.forward p
  refine ⟨q,le_antisymm (price_le_maximum q hb S) ?_⟩
  rw [div_eq_iff (Nat.cast_pos.mpr hb).ne'] at hp
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb),h.price,add_mul,← hp]
  exact_mod_cast hq

end QGCT.Gap.Slices.Cut
