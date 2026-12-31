module

public import QGCT.Gap.GuardXorCut

/-!
# Only a tie can save the fourth gate

If the new output costs less than four beyond the
cheaper old sign, both old signs were equally costly.
Both projected circuits are optimal. Every nonconstant
NOT signal survives with both polarities in each of them.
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

namespace Toggle

open BooleanSemantics
open QGCT.Gap.PairTests.Isolation.Xor (orient)

variable {p : Program signature (r+1) k} {a : BitString r} {w : Wire (r+1)}
  {c : Bool} {x y : Wire r} {ρ : BitString r → BitString n}


theorem loss_upper (hg : ¬Static g) (hp : solved g U p) (c : Bool) :
    baseline g U + (Xor.losses (Xor.pin c) p).card ≤ k := by
  obtain ⟨j,q,hq,_,hk,_⟩ := projection hg hp c
  exact (Nat.add_le_add_right ((baseline_le g U c).trans (poolCost_le q hq)) _).trans hk

theorem loss_equal (hg : ¬Static g) (hp : solved g U p)
    (hk : k ≤ baseline g U + 3) (c : Bool) : (Xor.losses (Xor.pin c) p).card = 3 := by
  have hh := Xor.dichotomy (Xor.target hg (p:=p) (hp (Set.mem_insert _ _))) c
  have := loss_upper hg hp c
  have := loss_upper hg hp (!c)
  omega

theorem lower (hg : ¬Static g) (hp : solved g U p) : baseline g U + 3 ≤ k := by
  by_contra! h
  have := loss_equal hg hp h.le false
  have := loss_upper hg hp false
  omega

def Carries (p : Program signature (r+1) k) (q : Program signature r m) (c : Bool) :=
  ∀ w ∈ flipped p, ¬Static w →
    ¬Flat (Xor.pin c) w ∧ w ∘ Xor.pin c ∈ available interpretation q ∧
      (Bool.not ∘ w) ∘ Xor.pin c ∈ available interpretation q

theorem optimal_projection (hg : ¬Static g) (hp : solved g U p)
    (hk : k ≤ baseline g U + 3) (c : Bool) :
    poolCost (insert (orient c g) U) = baseline g U ∧
    ∃ q : Program signature r (baseline g U),
      insert (orient c g) U ⊆ available interpretation q ∧ Carries p q c ∧
      q.cost bcost + 3 ≤ p.cost bcost ∧ q.cost notCost ≤ p.cost notCost := by
  obtain ⟨j,q,hq,hc,hk',hb,hn,hf⟩ := projection hg hp c
  have hd := loss_equal hg hp hk c
  have hh := baseline_le g U c
  have hl := poolCost_le q hq
  have he : j = baseline g U := by omega
  subst j
  refine ⟨by omega,q,hq,?_,by omega,hn⟩
  intro w hw hs
  have h : ¬Flat (Xor.pin c) w := by
    intro h
    have := hf _ hw h hs
    omega
  have h' : ¬Flat (Xor.pin c) (Bool.not ∘ w) := by
    intro he
    apply h
    intro s
    simpa using he s
  exact ⟨h,hc _ (both hw).1 (Or.inl h),hc _ (both hw).2 (Or.inl h')⟩

theorem tie (hg : ¬Static g) (hp : solved g U p) (hk : k ≤ baseline g U + 3) :
    poolCost (insert g U) = poolCost (insert (Bool.not ∘ g) U) := by
  have h := (optimal_projection hg hp hk false).1.trans (optimal_projection hg hp hk true).1.symm
  rwa [Xor.orient_zero,show orient true g = Bool.not ∘ g by funext x; simp [orient]] at h

theorem all_counts (hg : ¬Static g) (hu : Moving U) (hp : solved g U p)
    (hk : k ≤ baseline g U + 3) (c : Bool) :
    ∃ q : Program signature r (baseline g U),
      insert (orient c g) U ⊆ available interpretation q ∧ Carries p q c ∧
      q.cost bcost + 3 = p.cost bcost ∧ q.cost notCost = p.cost notCost := by
  obtain ⟨he,q,hq,hv,hb,hn⟩ := optimal_projection hg hp hk c
  obtain ⟨j,t,ht,hb',hn',ht'⟩ := prune q
  have hm : Moving (insert (orient c g) U) := by
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · exact Xor.oriented c hg
    exact hu w hw
  have hl := poolCost_le t (s:=insert (orient c g) U) (fun w hw => ht _ (hq hw) (hm w hw))
  have := p.cost_binaryCost_add_notCost.le.trans p.cost_nonconstantCost_le
  exact ⟨q,hq,hv,by omega,by omega⟩

end Toggle

end QGCT.Gap.PairTests.Isolation.Guard
