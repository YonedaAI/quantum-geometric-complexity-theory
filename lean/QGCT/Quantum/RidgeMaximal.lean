module

public import QGCT.Quantum.RidgeOffer

/-!
# Dispatches for four, five and six assigned labels
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {z : BitString n} {h : Fin C.size} {p : Wire n C.size} {b : Bool}
    {Y Z H : Finset (Fin C.size)} {S T : Finset (Fin n)} {f : Form (Wire n C.size)}
    {U V M : Finset (Fin C.size)} {X' : Finset (Fin n)} {W Y' : Finset (Fin C.size)} {α : Fin n}

open scoped Classical

def ExcludesPent (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) :=
  ∀ {T b U V F}, D.Pent k P X Y T b U V F → 3 ≤ F.card → ¬ D.Repeated k X Y F

def ExcludesUniform (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) :=
  ∀ {T b U V F}, D.Uniform k P X Y T b U V F → T.card ≤ F.card + 2 →
    (T.card = 5 ∨ (F ∩ D.marks T).card ≤ 1) → ¬ D.Repeated k X Y F

lemma ExcludesUniform.pent (a : D.ExcludesUniform k P X Y) : D.ExcludesPent k P X Y := by
  intro T b U V F p hf
  exact a p.toUniform (by rw [p.size];omega) (Or.inl p.size)

theorem Fortified.uniform (a : D.Fortified k P X Y) (hP : 1 ≤ P) :
    ∃ S T U V z f μ ν X' Y', D.Dispatch k (8*P) S T U V z f μ ν ∧
      D.ClearQuads k P X' Y' ∧ D.ExcludesUniform k P X' Y' ∧ X ⊆ X' ∧ Y ⊆ Y' ∧
      (D.singles k X' Y').card ≤ (D.singles k X Y).card ∧
      D.pressure X' Y' ≤ 974*(D.pressure X Y + 31*T.card + 1) +
        (D.singles k X Y).card + (D.costly k).card + Aᶜ.card := by
  obtain ⟨S,T,U,V,z,f,μ,ν,X',Y',h,hc,he,hx,hy,hs,hp⟩ := a.dispatch_saturated hP 6 (by decide)
  refine ⟨_,_,_,_,_,_,_,_,_,_,h,hc,?_,hx,hy,hs,hp⟩
  obtain ⟨M,W,rfl,hr,hw,hmax⟩ := he
  intro T' b U' V' F p hf hR hp
  obtain ⟨α,Z,H,G,μ',ν',h',hd,hg⟩ := p.offer hr hf hR hp hw
  have := hmax h' p.label_cap hd hg
  have := p.label_min
  omega

theorem Fortified.ridge (a : D.Fortified k P X Y) (hP : 1 ≤ P) :
    ∃ S T U V z f μ ν X' Y', D.Dispatch k (8*P) S T U V z f μ ν ∧
      D.ClearQuads k P X' Y' ∧ D.ExcludesPent k P X' Y' ∧ X ⊆ X' ∧ Y ⊆ Y' ∧
      (D.singles k X' Y').card ≤ (D.singles k X Y).card ∧
      D.pressure X' Y' ≤ 974*(D.pressure X Y + 31*T.card + 1) +
        (D.singles k X Y).card + (D.costly k).card + Aᶜ.card := by
  obtain ⟨S,T,U,V,z,f,μ,ν,X',Y',h,hc,he,hx,hy,hs,hp⟩ := a.uniform hP
  exact ⟨_,_,_,_,_,_,_,_,_,_,h,hc,he.pent,hx,hy,hs,hp⟩

end QGCT.Quantum.Residual.Frame
