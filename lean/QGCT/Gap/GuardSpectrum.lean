module

public import QGCT.Gap.GuardLift

/-!
# The complete gate counts for simultaneous partial tests

The gate counts can be prescribed as equalities. Trim
static signals and pad the three gate types while retaining
all the witnesses of the old partial problem.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}


variable {p : Program signature r k}

theorem Solves.pad (hp : Solves T U p) (o : Op) (m : ℕ) :
    ∃ q : Program signature r (k+m), Solves T U q ∧
      ∀ w, q.cost w = p.cost w + m*w o := by
  induction m with
  | zero => exact ⟨p,hp,fun _ => by simp⟩
  | succ m ih =>
    obtain ⟨q,hq,hh⟩ := ih
    obtain ⟨f,hf,hs⟩ := hq.main
    obtain ⟨t,hu,_,he⟩ := Slices.Full.append q o (fun _ => f) (fun _ => hf)
    refine ⟨t,⟨⟨f,hu hf,hs⟩,?_⟩,fun w => by rw [he,hh,Nat.succ_mul,add_assoc]⟩
    intro w hw
    obtain ⟨y,hy,hy'⟩ := hq.aux w hw
    exact ⟨y,hu hy,hy'⟩

theorem Solves.trim (hp : Solves T U p) (h : Both T) (hu : Active T U) :
    ∃ j, ∃ q : Program signature r j, Solves T U q ∧
      q.cost bcost ≤ p.cost bcost ∧ q.cost notCost ≤ p.cost notCost ∧
      q.cost bcost + q.cost notCost = j := by
  obtain ⟨j,q,hq,hb⟩ := prune p
  obtain ⟨f,hf,hs⟩ := hp.main
  refine ⟨j,q,⟨⟨f,hq f hf (hs.nonstatic h),hs⟩,?_⟩,hb⟩
  intro w hw
  obtain ⟨y,hy,hy'⟩ := hp.aux w hw
  exact ⟨y,hq y hy ((hu _ hw).of_eq Set.Subset.rfl hy').nonstatic,hy'⟩

def Counts (T : Tests r) (U : Pool r) (k b t : ℕ) : Prop :=
  ∃ p : Program signature r k, Solves T U p ∧ p.cost bcost = b ∧ p.cost notCost = t

theorem counts_iff (h : Both T) (hu : Active T U) (k b t : ℕ) :
    Counts T U k b t ↔ Budget T U k b t ∧ b+t ≤ k := by
  constructor
  · rintro ⟨p,hp,rfl,rfl⟩
    exact ⟨⟨_,p,hp,le_rfl,le_rfl,le_rfl⟩,
      p.cost_binaryCost_add_notCost.le.trans p.cost_nonconstantCost_le⟩
  rintro ⟨⟨u,p,hp,_,hb,ht⟩,hk⟩
  obtain ⟨v,q,hq,hb',ht',he⟩ := hp.trim h hu
  obtain ⟨s,hs,hs'⟩ := hq.pad .and (b-q.cost bcost)
  obtain ⟨r,hr,hr'⟩ := hs.pad .not (t-q.cost notCost)
  obtain ⟨z,hz,hz'⟩ := hr.pad (.const false) (k-(b+t))
  have hh : k = v + (b-q.cost bcost) + (t-q.cost notCost) + (k-(b+t)) := by omega
  rw [hh]
  refine ⟨z,hz,?_,?_⟩
  · rw [hz',hr',hs']
    change q.cost bcost + (b-q.cost bcost)*1 + (t-q.cost notCost)*0 + (k-(b+t))*0 = b
    omega
  rw [hz',hr',hs']
  change q.cost notCost + (b-q.cost bcost)*0 + (t-q.cost notCost)*1 + (k-(b+t))*0 = t
  omega

theorem counts (h : Both T) (hu : Active T U) (m k b t : ℕ) :
    Counts (expand T m) (along U m) (k+11*m) (b+11*m) t ↔ Counts T U k b t := by
  rw [counts_iff (h.expand m) (hu.many m),counts_iff h hu,budgets h hu]
  exact and_congr_right (fun _ => by omega)

theorem spectrum (h : Both T) (hu : Active T U) (m k b t : ℕ) :
    Counts (expand T m) (along U m) k b t ↔
      ∃ j d, k = j + 11*m ∧ b = d + 11*m ∧ Counts T U j d t := by
  constructor
  · rintro ⟨p,hp,rfl,rfl⟩
    obtain ⟨j,q,_,hk,hb,_⟩ := inverse h hu hp
    have hk' : k - 11*m + 11*m = k := by omega
    have hb' : p.cost bcost - 11*m + 11*m = p.cost bcost := by omega
    refine ⟨_,_,hk'.symm,hb'.symm,(counts h hu m _ _ _).mp ?_⟩
    rw [hk',hb']
    exact ⟨p,hp,rfl,rfl⟩
  rintro ⟨j,d,rfl,rfl,hp⟩
  exact (counts h hu m j d t).mpr hp

end QGCT.Gap.PairTests.Isolation.Guard
