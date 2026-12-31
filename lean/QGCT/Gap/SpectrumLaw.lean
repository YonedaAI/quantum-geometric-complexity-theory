module

public import QGCT.Gap.SpectrumBasis

/-!
# Closure laws for arbitrary Boolean pools

The batch spectrum permits any finite reserve if the reserve
is returned intact. The price spectrum records exact values
before dividing by the gate budget. With these conventions
zero always belongs to both spectra.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Spectrum

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V E I : Type} {n m k b N M : ℕ}

open Slices.Cut

variable {S : Pool n} {R c : ℕ}

def ExactAt (S : Pool n) (R N : ℕ) :=
  (reserveCost S R N : ℝ) = N*maximumPrice S

def BatchSizes (S : Pool n) (N : ℕ) := ∃ R, ExactAt S R N

def Budgets (S : Pool n) (b : ℕ) :=
  ∃ p : SubmodPrice n b, (p.value S : ℝ) = b*maximumPrice S

theorem price_iff (S : Pool n) (hb : 0 < b) :
    Budgets S b ↔ ∃ p : SubmodPrice n b, (p.value S : ℝ) / b = maximumPrice S := by
  simp only [Budgets,div_eq_iff (show (b:ℝ) ≠ 0 from (Nat.cast_pos.mpr hb).ne'),mul_comm (maximumPrice S)]

theorem price_zero (S : Pool n) : Budgets S 0 := by
  let p : SubmodPrice n 0 :=
    ⟨fun _ => 0,fun _ _ _ => le_rfl,rfl,fun _ _ => le_rfl,fun _ _ _ _ => le_rfl⟩
  exact ⟨p,by simp [p]⟩

def combine (p : SubmodPrice n N) (q : SubmodPrice n M) : SubmodPrice n (N+M) where
  value T := p.value T + q.value T
  mono _ _ h := Nat.add_le_add (p.mono h) (q.mono h)
  free := by rw [p.free,q.free,zero_add]
  submod T U := by
    have := p.submod T U
    have := q.submod T U
    omega
  step T o v hv := by
    have := p.step T o v hv
    have := q.step T o v hv
    omega

theorem price_law (S : Pool n) : Law (Budgets S) := by
  refine ⟨price_zero S,?_,?_⟩
  · rintro a b ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨combine p q,by simp only [combine,Nat.cast_add,add_mul,hp,hq]⟩
  obtain ⟨b,hb,h⟩ := maximumPrice_attained S
  exact ⟨b,hb,(price_iff S hb).mpr h⟩

theorem reserve_price (S : Pool n) (R N : ℕ) :
    N*maximumPrice S ≤ (reserveCost S R N : ℝ) := by
  obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained S
  obtain ⟨Z,_,h⟩ := reserve_spec S R N
  have ht := h.reserve_bound (score_feasible p hb)
  rw [score_empty,sub_zero] at ht
  rw [← hp,← score_cast p S]
  exact_mod_cast ht

theorem batch_iff (S : Pool n) (N : ℕ) :
    BatchSizes S N ↔ ∃ (Z : Multiset (Pool n)) (c : ℕ),
      Run (rules n) (Z+N • {∅}) (Z+N • {S}) c ∧ (c:ℝ) = N*maximumPrice S := by
  constructor
  · rintro ⟨R,hR⟩
    obtain ⟨Z,_,hr⟩ := reserve_spec S R N
    exact ⟨_,_,hr,hR⟩
  rintro ⟨Z,c,hr,hc⟩
  exact ⟨Z.card,le_antisymm ((Nat.cast_le.mpr (reserve_le rfl hr)).trans_eq hc)
    (reserve_price S _ _)⟩

theorem batch_law (S : Pool n) : Law (BatchSizes S) := by
  constructor
  · exact (batch_iff S 0).mpr ⟨0,0,by simp only [zero_smul]; exact Run.refl _,by simp⟩
  · intro N M hn hm
    obtain ⟨Z,c,hz,hc⟩ := (batch_iff S N).mp hn
    obtain ⟨W,d,hw,hd⟩ := (batch_iff S M).mp hm
    refine (batch_iff S _).mpr ⟨Z+W,c+d,?_,by rw [Nat.cast_add,Nat.cast_add,add_mul,hc,hd]⟩
    rw [add_smul,add_smul,add_add_add_comm Z W,add_add_add_comm Z W]
    exact hz.add hw
  obtain ⟨b,hb,p,hp,Z,N,c,hn,hr,hc⟩ := exact_certificate S
  refine ⟨N,hn,(batch_iff S N).mpr ⟨Z,c,hr,?_⟩⟩
  rw [← hp,← mul_div_assoc,eq_div_iff (Nat.cast_pos.mpr hb).ne']
  exact_mod_cast hc.symm

end QGCT.Gap.Cover.Spectrum
