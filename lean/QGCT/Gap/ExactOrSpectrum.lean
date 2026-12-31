module

public import QGCT.Gap.ExactOrRecover

/-!
# The exact gate-count spectrum after disjoint OR composition

The joint region in length, binary count and NOT count
translates by (11m,11m,0). This holds for upper bounds
and for literal counts, allowing unused gates in the latter.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

theorem chain_recover_joint (hg : ¬ Static g) {p : Program signature (r+7*m) k}
    (hp : chain g m ∈ available interpretation p) :
    ∃ j, ∃ q : Program signature r j, g ∈ available interpretation q ∧
      j + 11*m ≤ k ∧ q.cost bcost + 11*m ≤ p.cost bcost ∧ q.cost notCost ≤ p.cost notCost := by
  induction m generalizing k with
  | zero => exact ⟨_,p,hp,le_rfl,le_rfl,le_rfl⟩
  | succ m ih =>
    rw [chain] at hp
    obtain ⟨i,t,ht,hk,hb,hn⟩ := ExactOr.recover_joint (chain_nonstatic hg m) hp
    obtain ⟨j,q,hq,hj,hb',hn'⟩ := ih ht
    exact ⟨_,q,hq,by omega,by omega,hn'.trans hn⟩

theorem chain_resources (hg : ¬ Static g) (m k b t : ℕ) :
    Resources {chain g m} (k+11*m) (b+11*m) t ↔ Resources {g} k b t := by
  constructor
  · rintro ⟨u,p,hp,hk,hb,ht⟩
    obtain ⟨j,q,hq,hj,hb',ht'⟩ := chain_recover_joint hg (hp (Set.mem_singleton _))
    exact ⟨j,q,Set.singleton_subset_iff.mpr hq,by omega,by omega,ht'.trans ht⟩
  rintro ⟨u,p,hp,hk,hb,ht⟩
  obtain ⟨q,hq,hc,hn⟩ := lift_program m (hp (Set.mem_singleton _))
  exact ⟨_,q,Set.singleton_subset_iff.mpr hq,by omega,by omega,hn.le.trans ht⟩

theorem pad_gate (o : Op) (m : ℕ) {p : Program signature n k}
    (hp : f ∈ available interpretation p) :
    ∃ q : Program signature n (k+m), f ∈ available interpretation q ∧
      ∀ w, q.cost w = p.cost w + m*w o := by
  induction m with
  | zero => exact ⟨p,hp,fun _ => by simp⟩
  | succ m ih =>
    obtain ⟨q,hq,hh⟩ := ih
    obtain ⟨t,hu,_,he⟩ := Slices.Full.append q o (fun _ => f) (fun _ => hq)
    exact ⟨t,hu hq,fun w => by rw [he,hh,Nat.succ_mul,add_assoc]⟩

def GateCounts (f : Wire n) (k b t : ℕ) :=
  ∃ p : Program signature n k, f ∈ available interpretation p ∧
    p.cost bcost = b ∧ p.cost notCost = t

theorem GateCounts.iff_resources (hf : ¬ Static f) (k b t : ℕ) :
    GateCounts f k b t ↔ Resources {f} k b t ∧ b+t ≤ k := by
  constructor
  · rintro ⟨p,hp,rfl,rfl⟩
    exact ⟨⟨_,p,Set.singleton_subset_iff.mpr hp,le_rfl,le_rfl,le_rfl⟩,
      p.cost_binaryCost_add_notCost.le.trans p.cost_nonconstantCost_le⟩
  rintro ⟨⟨u,p,hp,_,hb,ht⟩,hk⟩
  obtain ⟨v,q,hq,hb',ht',he⟩ := prune p
  obtain ⟨s,hs,hs'⟩ := pad_gate .and (b-q.cost bcost) (hq f (hp (Set.mem_singleton _)) hf)
  obtain ⟨r,hr,hr'⟩ := pad_gate .not (t-q.cost notCost) hs
  obtain ⟨z,hz,hz'⟩ := pad_gate (.const false) (k-(b+t)) hr
  have hh : k = v + (b-q.cost bcost) + (t-q.cost notCost) + (k-(b+t)) := by omega
  rw [hh]
  refine ⟨z,hz,?_,?_⟩
  · rw [hz',hr',hs']
    change q.cost bcost + (b-q.cost bcost)*1 + (t-q.cost notCost)*0 + (k-(b+t))*0 = b
    omega
  rw [hz',hr',hs']
  change q.cost notCost + (b-q.cost bcost)*0 + (t-q.cost notCost)*1 + (k-(b+t))*0 = t
  omega

theorem chain_counts (hg : ¬ Static g) (m k b t : ℕ) :
    GateCounts (chain g m) (k+11*m) (b+11*m) t ↔ GateCounts g k b t := by
  rw [GateCounts.iff_resources (chain_nonstatic hg m),GateCounts.iff_resources hg,
    chain_resources hg]
  exact and_congr_right (fun _ => by omega)

theorem chain_spectrum (hg : ¬ Static g) (m k b t : ℕ) :
    GateCounts (chain g m) k b t ↔
      ∃ j d, k = j + 11*m ∧ b = d + 11*m ∧ GateCounts g j d t := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl,rfl⟩ := h
    obtain ⟨j,q,hq,hk,hb,_⟩ := chain_recover_joint hg hp
    have hu : k - 11*m + 11*m = k := by omega
    have hv : p.cost bcost - 11*m + 11*m = p.cost bcost := by omega
    refine ⟨_,_,hu.symm,hv.symm,(chain_counts hg m _ _ _).mp ?_⟩
    rw [hu,hv]
    exact ⟨p,hp,rfl,rfl⟩
  rintro ⟨j,d,rfl,rfl,h⟩
  exact (chain_counts hg m j d t).mpr h
end QGCT.Gap.PairTests.Isolation