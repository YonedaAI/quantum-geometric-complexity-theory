module

public import QGCT.Gap.GuardTasks

/-!
# Extending a joint circuit

Keep every old output while introducing the new
seven-bit terms. The old auxiliary tests then hold
on the smaller negative class.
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

theorem grow (e : Vertex ⊕ Fin r ≃ Fin n) (hp : g ∈ available interpretation p) :
    ∃ q : Program signature n (k+11), joined e g ∈ available interpretation q ∧
      extend e (available interpretation p) ⊆ available interpretation q ∧
      ∀ w, q.cost w = p.cost w + 3*w .and + 8*w .or := by
  obtain ⟨t,ht,hc⟩ := construct (p:=p) e Set.Subset.rfl
  have hu : seven ∘ left e ∈ available interpretation t := ht (Or.inl (Set.mem_singleton _))
  have hv : extend e (available interpretation p) ⊆ available interpretation t :=
    fun _ ha => ht (Or.inr ha)
  obtain ⟨q,hq',hq,hw⟩ := join_wire t hu (hv ⟨g,hp,rfl⟩)
  exact ⟨q,hq,hv.trans hq',fun w => by rw [hw,hc]; omega⟩

theorem advance (m : ℕ) (hp : g ∈ available interpretation p) :
    ∃ q : Program signature (r+7*m) (k+11*m), chain g m ∈ available interpretation q ∧
      along (available interpretation p) m ⊆ available interpretation q ∧
      q.cost bcost = p.cost bcost + 11*m ∧ q.cost notCost = p.cost notCost := by
  induction m with
  | zero => exact ⟨p,hp,Set.Subset.rfl,rfl,rfl⟩
  | succ m ih =>
    obtain ⟨v,hv,hU,hb,hn⟩ := ih
    obtain ⟨q,hq,hq',hc⟩ := grow (next (r+7*m)) hv
    rw [Nat.mul_succ 11 m,← add_assoc,chain,along]
    refine ⟨q,hq,(Set.image_mono hU).trans hq',?_,?_⟩
    · rw [hc,hb]
      change p.cost bcost + 11*m + 3*1 + 8*1 = _
      omega
    rw [hc,hn]
    rfl

theorem along_mono {V : Pool r} (h : U ⊆ V) (m : ℕ) :
    along U m ⊆ along V m := by
  induction m with
  | zero => exact h
  | succ m ih => rw [along,along]; exact Set.image_mono ih

theorem Solves.forward (hp : Solves T U p) (m : ℕ) :
    ∃ q : Program signature (r+7*m) (k+11*m), Solves (expand T m) (along U m) q ∧
      q.cost bcost = p.cost bcost + 11*m ∧ q.cost notCost = p.cost notCost := by
  obtain ⟨g,hg,hs⟩ := hp.main
  obtain ⟨q,hq,hq',hc⟩ := advance m hg
  refine ⟨q,⟨⟨_,hq,hs.chain m⟩,?_⟩,hc⟩
  suffices ∀ w ∈ along U m, ∃ y ∈ along (available interpretation p) m,
      Set.EqOn y w (expand T m).zeros by
    intro w hw
    obtain ⟨y,hy,he⟩ := this _ hw
    exact ⟨y,hq' hy,he⟩
  clear hq hq' hc q
  induction m with
  | zero => exact hp.aux
  | succ m ih =>
    rw [along,along,expand]
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨y,hy,he⟩ := ih _ hw
    exact ⟨_,⟨y,hy,rfl⟩,fun _ hs => he hs.2⟩

def Budget (T : Tests r) (U : Pool r) (k b t : ℕ) : Prop :=
  ∃ j, ∃ p : Program signature r j, Solves T U p ∧
    j ≤ k ∧ p.cost bcost ≤ b ∧ p.cost notCost ≤ t

theorem budgets (h : Both T) (hu : Active T U) (m k b t : ℕ) :
    Budget (expand T m) (along U m) (k+11*m) (b+11*m) t ↔ Budget T U k b t := by
  constructor
  · rintro ⟨j,p,hp,hk,hb,ht⟩
    obtain ⟨l,q,hq,hk',hb',ht'⟩ := inverse h hu hp
    exact ⟨l,q,hq,by omega,by omega,ht'.trans ht⟩
  rintro ⟨j,p,hp,hk,hb,ht⟩
  obtain ⟨q,hq,hb',ht'⟩ := hp.forward m
  exact ⟨_,q,hq,by omega,by omega,ht'.le.trans ht⟩

end QGCT.Gap.PairTests.Isolation.Guard
