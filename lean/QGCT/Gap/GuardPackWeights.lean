module

public import QGCT.Gap.GuardPackSpectrum

/-!
# The exact price of a list under arbitrary gate tariffs

Count every binary gate with a common nonnegative weight,
NOT with a second weight, and each constant line with a
third. The comparison list translates the attainable cost
set, including on pools with prescribed constant outputs.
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

namespace Pack

variable {L : List (Wire r × ℕ)}


variable {α β γ : ℝ}

/-- Here b counts AND and OR, t counts NOT, and c counts constants. -/
def Prices (α β γ : ℝ) (U : Pool r) : Set ℝ :=
  {x | ∃ b t c : ℕ, Raw U (b+t+c) b t ∧ α*b + β*t + γ*c = x}

def optimum (α β γ : ℝ) (U : Pool r) := sInf (Prices α β γ U)

theorem nonempty (α β γ : ℝ) (U : Pool r) : (Prices α β γ U).Nonempty := by
  obtain ⟨p,hp⟩ := poolCost_spec U
  have hh := p.cost_binaryCost_add_notCost.le.trans p.cost_nonconstantCost_le
  refine ⟨_,p.cost bcost,p.cost notCost,poolCost U - (p.cost bcost + p.cost notCost),?_,rfl⟩
  rw [Nat.add_sub_cancel' hh]
  exact ⟨p,hp,rfl,rfl⟩

theorem bounded (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ) (U : Pool r) :
    BddBelow (Prices α β γ U) := by
  refine ⟨0,?_⟩
  rintro _ ⟨b,t,c,_,rfl⟩
  positivity

theorem prices (h : Valid L) (U : Pool r) (α β γ : ℝ) :
    Prices α β γ (outputs L U) = (fun x => x + α*extra L) '' Prices α β γ (demand L U) := by
  ext x
  constructor
  · rintro ⟨b,t,c,hp,rfl⟩
    obtain ⟨j,i,hj,hi,hq⟩ := (spectrum_all h U _ _ _).mp hp
    have he : j = i+t+c := by omega
    rw [he] at hq
    refine ⟨_,⟨i,t,c,hq,rfl⟩,?_⟩
    rw [hi,Nat.cast_add]
    ring
  rintro ⟨_,⟨b,t,c,hp,rfl⟩,rfl⟩
  exact ⟨b+extra L,t,c,(spectrum_all h U _ _ _).mpr ⟨b+t+c,b,by omega,rfl,hp⟩,
    by rw [Nat.cast_add]; ring⟩

theorem weighted (h : Valid L) (U : Pool r) (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ) :
    optimum α β γ (outputs L U) = optimum α β γ (demand L U) + α*extra L := by
  unfold optimum
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    apply le_csInf (nonempty _ _ _ _)
    intro x hx
    rw [sub_le_iff_le_add]
    apply csInf_le (bounded ha hb hc _)
    rw [prices h]
    exact ⟨x,hx,rfl⟩
  apply le_csInf (nonempty _ _ _ _)
  intro x hx
  rw [prices h] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact add_le_add_left (csInf_le (bounded ha hb hc _) hy) _

end Pack

end QGCT.Gap.PairTests.Isolation.Guard
