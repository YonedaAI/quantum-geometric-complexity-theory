module

public import QGCT.Gap.ExactOrMonitor

/-!
# Actual work at one positive-alarm gate

A non-silent binary gate is simulated only if neither
argument was suppressed. A suppressed output then costs
one additional slot in the alarm readout.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.ExactOr

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open Certificate
open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z u v w : Wire n}
  {A : Book n} {G : Finset (Wire n)} {ρ σ : Slice n r}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {hg : g (ground r) = false}
  {R : BitString r → Prop} {a b : BitString r} {p q : Row} {i j l : Vertex}

variable {Q : Program signature r m} {Q' : Program signature r k}
  {W : Finset (Wire r)} {d c : ℕ} {F : Bool → Bool → Bool}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

def openCost (P : Scheme D) (A : Book n) (ρ : Slice n r) (z : Wire n) :=
  if ∀ x ∈ P.args z, ¬Good P A ρ x then 1 else 0

def charge (P : Scheme D) (A : Book n) (ρ : Slice n r) (z : Wire n) :=
  if silent P A ρ z then 0 else openCost P A ρ z + (if Good P A ρ z then 1 else 0)

theorem Watch.reduce (h : Watch P A ρ b Q W G) (hs : ¬ExactOr.silent P A ρ z)
    (hx : x ∈ base n ∪ G) (hy : y ∈ base n ∪ G)
    (ha : P.args z = {x,y}) (hh : Good P A ρ x)
    (hF : F = Bool.and ∨ F = Bool.or) (hv : v ∈ A)
    (hx' : A.tag u = x) (hy' : A.tag v = y) (hz' : A.tag (entry F u v) = z) :
    Models ρ b Q W (entry F u v) := by
  have hn : ¬ Good P A ρ y := fun h => hs (Or.inr (by simp [ha,hh,h]))
  have hc : ¬ Controls ρ x z := fun hc => hs
    (Or.inl (Or.inr ⟨_,by simp [ha],hh,hc⟩))
  obtain ⟨w,hw,hv⟩ := h.active _ hy hn _ hv hy'
  refine ⟨w,hw,?_⟩
  intro s hs
  have ht := h.calm _ hx hh s hs
  rw [← hx'] at ht
  have hu : u (ρ.map s) = u (ref ρ) := by simpa [Book.tag] using ht
  rw [hv s hs,entry,hu,neutral hF hx' hz' hc]

theorem Watch.simulate (h : Watch P A ρ b Q W G) (hg : Actual P A)
    (hz : z ∈ P.gates) (he : ∀ x ∈ P.args z, x ∈ base n ∪ G) (hs : ¬ExactOr.silent P A ρ z) :
    ∃ k, ∃ Q' : Program signature r k, available interpretation Q ⊆ available interpretation Q' ∧
      Ready ρ A b Q' W z ∧ k + Q.cost bcost ≤ m + Q'.cost bcost + A.due ρ z ∧
      Q'.cost bcost ≤ Q.cost bcost + openCost P A ρ z := by
  obtain ⟨x,y,_,ha,F,hF,u,hu,v,hv,hx',hy',hw,hz'⟩ := hg z hz
  have hx := he x (by simp [ha])
  have hy := he y (by simp [ha])
  have hh : ∃ k, ∃ Q' : Program signature r k,
      available interpretation Q ⊆ available interpretation Q' ∧ Models ρ b Q' W (entry F u v) ∧
      k + Q.cost bcost ≤ m + Q'.cost bcost ∧ Q'.cost bcost ≤ Q.cost bcost + openCost P A ρ z := by
    by_cases h₁ : Good P A ρ x
    · exact ⟨_,Q,Set.Subset.rfl,h.reduce hs hx hy ha h₁ hF hv hx' hy' hz',
        le_rfl,Nat.le_add_right _ _⟩
    by_cases h₂ : Good P A ρ y
    · have ht : entry F u v = entry F v u := by
        funext s
        rcases hF with rfl|rfl
        · exact Bool.and_comm _ _
        exact Bool.or_comm _ _
      rw [ht] at hz' ⊢
      exact ⟨_,Q,Set.Subset.rfl,h.reduce hs hy hx (ha.trans (pair_comm _ _)) h₂ hF hu hy' hx' hz',
        le_rfl,Nat.le_add_right _ _⟩
    have hc : openCost P A ρ z = 1 := ite_eq_left (by simp [ha,h₁,h₂])
    obtain ⟨s,hs,hs'⟩ := h.active _ hx h₁ _ hu hx'
    obtain ⟨t,ht,ht'⟩ := h.active _ hy h₂ _ hv hy'
    obtain ⟨Q',hq,hv',hc'⟩ := Stock.binary hF hs ht
    exact ⟨_,Q',hq,⟨_,hv',fun a hh => by simp [entry,hs' a hh,ht' a hh]⟩,by rw [hc']; omega,
      by rw [hc,hc']⟩
  obtain ⟨k,Q',hq,hm,hk,hc⟩ := hh
  obtain ⟨j,V,hv,hs',hj,hc'⟩ := supply hm hw
  rw [hz'] at hs' hj
  exact ⟨_,V,hq.trans hv,hs',by omega,hc'.le.trans hc⟩

theorem Budget.step (h : Budget P A ρ b G c d) (ha : Actual P A)
    (hz : z ∈ P.gates) (he : ∀ x ∈ P.args z, x ∈ base n ∪ G) :
    Budget P A ρ b (insert z G) (c + A.due ρ z) (d + charge P A ρ z) := by
  obtain ⟨m,Q,W,hw,hb,hd⟩ := h
  by_cases hs : silent P A ρ z
  · exact ⟨_,Q,_,hw.silent hz he hs,by omega,by omega⟩
  obtain ⟨k,Q',hq,hu,hk,hc⟩ := hw.simulate ha hz he hs
  rw [charge,ite_eq_right hs]
  by_cases hh : Good P A ρ z
  · obtain ⟨V,hv,hv'⟩ := hw.emit hq hh (must_have_low hh hs) hu
    rw [ite_eq_left hh]
    exact ⟨_,Q',_,hv,by omega,by omega⟩
  rw [ite_eq_right hh]
  exact ⟨_,Q',_,hw.extend hq hh (hu.active hh),by omega,by omega⟩

end QGCT.Gap.PairTests.Isolation.ExactOr
