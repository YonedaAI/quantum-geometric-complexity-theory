module

public import QGCT.Gap.CutIndicators

/-!
# Coverage certificates for binary gates

Both local operations preserve integral coverage valuations.
A restriction leaves the gate budget unchanged. Combining two
branches doubles it, including when both branches use different
coverage valuations.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Branch

variable {n m b c d N : ℕ} {ρ : BitString m → BitString n}
  {S T : Pool n} {f : BooleanFunction n} {i : Fin n}

structure Certificate (n b : ℕ) where
  value : Pool n → ℕ
  cover : SumOf value
  free : value (inputs n) = 0
  step (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n) :
    (∀ i, v i ∈ S) → value (insert (applyGate o v) S) ≤ value S + b*binary o

namespace Certificate

def price (p : Certificate n b) : SubmodPrice n b where
  value := p.value
  free := p.free
  mono := p.cover.mono
  submod := p.cover.square
  step S o v hv := (p.step S o v hv).trans
    (Nat.add_le_add_left (by cases o <;> simp [binary]) _)

def zero (n b : ℕ) : Certificate n b where
  value _ := 0
  cover := SumOf.zero n
  free := rfl
  step _ _ _ _ := Nat.zero_le _

theorem sound (p : Certificate n b) {A B : Multiset (Pool n)} (h : Run (binRules n) A B c) :
    (B.map p.value).sum ≤ (A.map p.value).sum + b*c := by
  induction h with
  | refl => simp
  | cons u hu Z _ ih =>
    have he : (u.give.map p.value).sum ≤ (u.take.map p.value).sum + b*u.cost := by
      rcases (mem_weightedRules _ _).mp hu with
        rfl|⟨S,T,hs,rfl⟩|⟨S,T,rfl⟩|⟨S,o,v,hv,rfl⟩
      · simp [seed,p.free]
      · simpa [Batch.discard] using p.cover.mono hs
      · simpa [exchange] using p.cover.square S T
      simpa [weightedGate] using p.step S o v hv
    simp only [Multiset.map_add,Multiset.sum_add,Nat.mul_add] at ih ⊢
    omega

theorem one (p : Certificate n b) (h : Run (binRules n) {S} {T} c) :
    p.value T ≤ p.value S + b*c := by simpa using p.sound h

def lift (p : Certificate m b) (hρ : Simple ρ) : Certificate n b where
  value S := p.value (project ρ S) + b*(paid ρ S).card
  cover := (p.cover.projected ρ).add ((SumOf.directions ρ).scale b)
  free := by
    simp only [paid_inputs,card_empty,Nat.mul_zero,Nat.add_zero]
    exact Nat.eq_zero_of_le_zero ((p.cover.mono (project_inputs hρ)).trans p.free.le)
  step S o v hv := by
    obtain ⟨r,hr,he⟩ := gate_savings (w := binary) (b := 1) ρ le_rfl le_rfl S o v hv
    rw [Nat.one_mul,Nat.one_mul] at he
    linarith only [p.one hr,Nat.mul_le_mul_left b he]

theorem mark_cover (P : Branch.Test n) (x : BitString n) :
    SumOf (Branch.mark P x) := by
  have he : Branch.mark P x = Cover.mark (P x) := by
    funext S
    by_cases h : Branch.Has P x S
    · have hh : ∃ f ∈ S, P x f := h
      simp only [Branch.mark,Cover.mark,ite_eq_left h,ite_eq_left hh]
    have hh : ¬∃ f ∈ S, P x f := h
    simp only [Branch.mark,Cover.mark,ite_eq_right h,ite_eq_right hh]
  rw [he]
  exact SumOf.atom _

def combine (p q : Certificate n b) (x : BitString n) : Certificate (n+1) (2*b) where
  value S := p.value (side false S) + q.value (side true S) +
    2*b*Branch.mark Branch.Mixed x S + b*Branch.mark Strong x S
  cover := (((p.cover.arm false).add (q.cover.arm true)).add
    ((mark_cover Branch.Mixed x).scale (2*b))).add ((mark_cover Strong x).scale b)
  free := by
    have h₁ := p.one (co_seed false n)
    have h₂ := q.one (co_seed true n)
    have hp : p.value ∅ = 0 := Nat.eq_zero_of_le_zero
      ((p.cover.mono (Set.empty_subset _)).trans p.free.le)
    have hq : q.value ∅ = 0 := Nat.eq_zero_of_le_zero
      ((q.cover.mono (Set.empty_subset _)).trans q.free.le)
    have hm : ¬ Has Branch.Mixed x (inputs (n+1)) := by
      rintro ⟨_,hf,hu⟩
      exact mixed_input x hf hu
    have hs : ¬ Has Strong x (inputs (n+1)) := by
      rintro ⟨_,hf,hu⟩
      exact mixed_input x hf hu.mixed
    simp only [Branch.mark,ite_eq_right hm,ite_eq_right hs,Nat.mul_zero] at h₁ h₂ ⊢
    omega
  step S o v hv := by
    obtain ⟨l,r,u,t,hl,hr,hu,ht,hc⟩ := split_gate S o v hv
    rw [view_single,view_single] at hl hr
    have ha := hu.each x
    have hd := ht.each x
    simp only [count_single] at ha hd
    linarith only [p.one hl,q.one hr,Nat.mul_le_mul_left (2*b) ha,Nat.mul_le_mul_left b hd,
      Nat.mul_le_mul_left b hc]

theorem combine_value {f : BooleanFunction (n+1)} {x : BitString n} (p q : Certificate n b)
    (hx : Strong x f) :
    (p.combine q x).value {f} =
      p.value {cof false f} + q.value {cof true f} + 3*b := by
  have hm : Has Branch.Mixed x {f} := ⟨_,rfl,hx.mixed⟩
  have hs : Has Strong x {f} := ⟨_,rfl,hx⟩
  simp only [combine,side_single,Branch.mark,ite_eq_left hm,ite_eq_left hs]
  omega

end Certificate

end QGCT.Gap.Slices.Cut.Cover
