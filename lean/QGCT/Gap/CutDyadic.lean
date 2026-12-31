module

public import QGCT.Gap.CutCertificate
public import QGCT.Gap.CutBlock

/-!
# Price bounds with explicit dyadic budgets

The two integer parameters record the logarithm of the gate budget
and the lower bound in half-gate units. Each local pivot gains three
half-gates and doubles the budget. A block of d simultaneous tests
therefore multiplies the budget by exactly 2^d.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Branch

variable {n m b c d N : ℕ} {ρ : BitString m → BitString n}
  {S T : Pool n} {f : BooleanFunction n} {i : Fin n}

variable {k r : ℕ} {u : BooleanFunction m}

def Earn (f : BooleanFunction n) (k r : ℕ) : Prop :=
  ∃ p : Certificate n (2^k), 2^k*r ≤ 2*p.value {f}

theorem Earn.zero (f : BooleanFunction n) (k : ℕ) : Earn f k 0 :=
  ⟨Certificate.zero _ _,by simp⟩

theorem Earn.restrict (h : Earn u k r) (hρ : Simple ρ) (he : f ∘ ρ = u)
    (hu : Function.Surjective u) (hd : d ≤ (paid ρ {f}).card) :
    Earn f k (r+2*d) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.lift hρ,?_⟩
  simp only [Certificate.lift,project_singleton (live_of_surjective he hu),he]
  linarith only [hp,Nat.mul_le_mul_left (2^k) hd]

theorem Earn.project (h : Earn u k r) (hρ : Simple ρ) (he : f ∘ ρ = u)
    (hu : Function.Surjective u) : Earn f k r := by
  simpa only [Nat.mul_zero,Nat.add_zero] using h.restrict hρ he hu (Nat.zero_le _)

theorem Earn.first {f : BooleanFunction (n+1)} {x : BitString n}
    (hx : Strong x f) (hl : Earn (cof false f) k r) (hr : Earn (cof true f) k r) :
    Earn f (k+1) (r+3) := by
  obtain ⟨p,hp⟩ := hl
  obtain ⟨q,hq⟩ := hr
  unfold Earn
  rw [pow_succ,mul_comm (2^k)]
  refine ⟨p.combine q x,?_⟩
  rw [Certificate.combine_value _ _ hx]
  linarith only [hp,hq]

theorem Earn.pivot_aux {f : BooleanFunction (n+1)} {i : Fin (n+1)}
    (hu : Uses f i) (hv : ∀ a, Function.Surjective (f ∘ pin i a))
    (h : ∀ a, Earn (f ∘ pin i a) k r) : Earn f (k+1) (r+3) := by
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
  have hc (a) := (h a).project (drop_simple i) (he a) (hv a)
  have hρ : Simple (relabel e) := fun j _ => ⟨e j,fun _ => rfl⟩
  exact (first hs (hc false) (hc true)).project hρ rfl (relabel_onto _ (surjective_of_uses hu))

theorem Earn.pivot (hu : Uses f i) (hv : ∀ a, Function.Surjective (f ∘ pin i a))
    (h : ∀ a, Earn (f ∘ pin i a) k r) : Earn f (k+1) (r+3) := by
  cases n
  · exact Fin.elim0 i
  exact pivot_aux hu hv h

variable {I X : Type*} [DecidableEq I] {D : Finset I}
  {F : Finset I → X → BooleanFunction n} {v : I → Fin n}

theorem Earn.partial (h : Exposure D v F) (hd : ∀ x, Earn (F D x) k r)
    {A : Finset I} (ha : A ⊆ D) (x : X) :
    Earn (F A x) (k+(D \ A).card) (r+3*(D \ A).card) := by
  by_cases eq : A = D
  · subst A; simpa using hd x
  obtain ⟨i,hi,hn⟩ := (ssubset_iff_of_subset ha).mp (ssubset_of_subset_of_ne ha eq)
  have hc : (D \ A).card = (D \ insert i A).card + 1 := by
    rw [card_sdiff_of_subset ha,card_sdiff_of_subset (insert_subset hi ha),card_insert_of_notMem hn]
    have := card_lt_card (ssubset_iff_of_subset ha |>.mpr ⟨i,hi,hn⟩)
    omega
  rw [hc,Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
  have he : i ∈ D \ A := mem_sdiff.mpr ⟨hi,hn⟩
  apply Earn.pivot (h.relevant A ha x i he)
  · intro b
    obtain ⟨y,hy⟩ := h.next A ha x i he b
    rw [hy]
    exact h.live _ (insert_subset hi ha) y
  intro b
  obtain ⟨y,hy⟩ := h.next A ha x i he b
  rw [hy]
  exact Earn.partial h hd (insert_subset hi ha) y
termination_by (D \ A).card
decreasing_by omega

theorem Earn.block (h : Exposure D v F) (hd : ∀ x, Earn (F D x) k r) (x : X) :
    Earn (F ∅ x) (k+D.card) (r+3*D.card) := by
  simpa only [sdiff_empty] using Earn.partial h hd (empty_subset _) x

end QGCT.Gap.Slices.Cut.Cover
