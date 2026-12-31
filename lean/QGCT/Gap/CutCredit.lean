module

public import QGCT.Gap.CutDyadic
public import QGCT.Gap.BranchJump

/-!
# Combining coverage values from unequal branches

A real lower bound is always accompanied by a finite integral
coverage certificate. Branch certificates can have different
gate budgets and different scores.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Branch

variable {n m b c : ℕ} {ρ : BitString m → BitString n} {r s : ℝ}
  {f : BooleanFunction n} {u : BooleanFunction m} {i : Fin n}

def Certificate.scale (p : Certificate n b) (c : ℕ) : Certificate n (c*b) where
  value S := c*p.value S
  cover := p.cover.scale c
  free := by simp [p.free]
  step S o v hv := by
    rw [Nat.mul_assoc,← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (p.step S o v hv)

def Credit (f : BooleanFunction n) (r : ℝ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∃ p : Certificate n b, b*r ≤ p.value {f}

theorem Credit.zero (f : BooleanFunction n) : Credit f 0 :=
  ⟨1,Nat.one_pos,Certificate.zero _ _,by simp⟩

theorem Credit.mono (h : Credit f r) (hs : s ≤ r) : Credit f s := by
  obtain ⟨b,hb,p,hp⟩ := h
  exact ⟨b,hb,p,(mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg b)).trans hp⟩

theorem Credit.restrict (h : Credit u r) (hρ : Simple ρ) (he : f ∘ ρ = u)
    (hu : Function.Surjective u) (hd : c ≤ (paid ρ {f}).card) :
    Credit f (r+c) := by
  obtain ⟨b,hb,p,hp⟩ := h
  refine ⟨b,hb,p.lift hρ,?_⟩
  simp only [Certificate.lift,project_singleton (live_of_surjective he hu),he,
    Nat.cast_add,Nat.cast_mul,mul_add]
  exact add_le_add hp (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (Nat.cast_nonneg _))

theorem Credit.project (h : Credit u r) (hρ : Simple ρ) (he : f ∘ ρ = u)
    (hu : Function.Surjective u) : Credit f r := by
  simpa using h.restrict hρ he hu (Nat.zero_le _)

theorem Credit.expand {b : ℕ} (p : Certificate n b) (hp : b*r ≤ p.value {f}) (c : ℕ) :
    ∃ q : Certificate n (b*c), (b*c:ℕ)*r ≤ q.value {f} := by
  rw [Nat.mul_comm]
  refine ⟨p.scale c,?_⟩
  simp only [Certificate.scale,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)

theorem Credit.first {f : BooleanFunction (n+1)} {x : BitString n}
    (hx : Strong x f) (hl : Credit (cof false f) r) (hr : Credit (cof true f) s) :
    Credit f ((r+s+3)/2) := by
  obtain ⟨a,ha,p,hp⟩ := hl
  obtain ⟨b,hb,q,hq⟩ := hr
  obtain ⟨P,hP⟩ := expand p hp b
  have hh := expand q hq a
  rw [Nat.mul_comm b] at hh
  obtain ⟨Q,hQ⟩ := hh
  refine ⟨_,Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos ha hb),P.combine Q x,?_⟩
  rw [Certificate.combine_value _ _ hx]
  push_cast at hP hQ ⊢
  linarith only [hP,hQ]

theorem Credit.pivot_aux {f : BooleanFunction (n+1)} {i : Fin (n+1)}
    (hu : Uses f i) (hv : ∀ a, Function.Surjective (f ∘ pin i a))
    (hl : Credit (f ∘ pin i false) r) (hr : Credit (f ∘ pin i true) s) :
    Credit f ((r+s+3)/2) := by
  let e := Equiv.swap 0 i
  let g := f ∘ relabel e
  have he (a) : cof a g ∘ dropAt i = f ∘ pin i a :=
    funext fun x => congrArg f (fill i a x)
  obtain ⟨x,hx⟩ := pin_change hu
  have hs : Strong (dropAt i x) g := by
    refine ⟨?_,fun a => ?_⟩
    · exact (congrFun (he false) x).trans_ne (hx.trans_eq (congrFun (he true) x).symm)
    rintro ⟨b,hb⟩
    apply live_of_surjective (he a) (hv a)
    exact ⟨b,by rw [hb]; rfl⟩
  have hc := first hs (hl.project (drop_simple i) (he false) (hv false))
    (hr.project (drop_simple i) (he true) (hv true))
  have hρ : Simple (relabel e) := fun j _ => ⟨e j,fun _ => rfl⟩
  exact hc.project hρ rfl (relabel_onto _ (surjective_of_uses hu))

theorem Credit.pivot (hu : Uses f i) (hv : ∀ a, Function.Surjective (f ∘ pin i a))
    (hl : Credit (f ∘ pin i false) r) (hr : Credit (f ∘ pin i true) s) :
    Credit f ((r+s+3)/2) := by
  cases n
  · exact Fin.elim0 i
  exact pivot_aux hu hv hl hr

theorem Credit.price (h : Credit f r) : r ≤ maximumPrice {f} := by
  obtain ⟨b,hb,p,hp⟩ := h
  apply le_trans _ (price_le_maximum p.price hb {f})
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb),mul_comm]
  exact hp

theorem Credit.reserve (h : Credit f r) (R N : ℕ) :
    N*r ≤ (reserveCost {f} R N:ℝ) := by
  obtain ⟨b,hb,p,hp⟩ := h
  obtain ⟨Z,_,hc⟩ := reserve_spec {f} R N
  obtain ⟨c,d,hr,_,he⟩ := decompose hc
  have hu := p.sound hr
  have hz : p.value ∅ = 0 := Nat.eq_zero_of_le_zero
    ((p.cover.mono (Set.empty_subset _)).trans p.free.le)
  simp only [Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,Multiset.sum_add,
    Multiset.sum_nsmul,Multiset.sum_singleton,nsmul_eq_mul,Nat.cast_id,hz,Nat.mul_zero] at hu
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hb)
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg N)).trans
  exact_mod_cast (le_trans (by omega : N*p.value {f} ≤ b*c)
    (Nat.mul_le_mul_left b (by omega : c ≤ reserveCost {f} R N)))

end QGCT.Gap.Slices.Cut.Cover
