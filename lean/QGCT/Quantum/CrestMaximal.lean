module

public import QGCT.Quantum.CrestReserve

/-!
# Exclude every four-leaf component by a maximal dispatch
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {z : BitString n} {g h : Fin C.size} {p : Wire n C.size} {b : Bool}
    {Y Z H : Finset (Fin C.size)} {S T : Finset (Fin n)} {U V L M : Finset (Fin C.size)}
    {X' : Finset (Fin n)} {B : Finset (Fin C.size)} {W Y' : Finset (Fin C.size)}
    {z' : BitString n} {α : Fin n}

open scoped Classical

variable {f f' : Fin C.size → Form (Wire n C.size)} {μ μ' ν ν' : Fin n → Fin C.size}
    {T' : Finset (Fin n)} {V' : Finset (Fin C.size)}

lemma singles_sub (hx : X ⊆ S) (hy : Y ⊆ U) :
    D.singles k S U ⊆ D.singles k X Y :=
  filter_subset_filter _ (selected_sub hx hy)

/-- All terminals are protected by reserving a reader for each scarce
operand before testing for another packet. -/
def Saturated (D : Frame C A π) (k P w : ℕ) (X : Finset (Fin n)) (Y : Finset (Fin C.size)) :=
  ∃ M W, Y = M ∪ W ∧ D.Regular k P X M ∧
    (∀ {w p H T b}, D.OuterWire k X M H w → Disjoint (M ∪ W) H →
        T.card ≤ 6 → D.Holds (8*P) T b 28 (fun x => traceAt C x p = traceAt C x w) →
        ∃ v ∉ M, v ∉ H ∧ D.Promise (8*P) T (fun _ => b) b p v) ∧
    ∀ {T α H Z G μ ν b}, D.Dispatch k (8*P) T {α} H Z (fun _ => b) G μ ν →
      T.card ≤ w → Disjoint X (T ∪ {α}) → Disjoint M (H ∪ Z) → T.card = 0

theorem Fortified.dispatch_saturated (a : D.Fortified k P X Y) (hP : 1 ≤ P)
    (w : ℕ) (hw' : 4 ≤ w) :
    ∃ S T U V z f μ ν X' Y', D.Dispatch k (8*P) S T U V z f μ ν ∧
      D.ClearQuads k P X' Y' ∧ D.Saturated k P w X' Y' ∧ X ⊆ X' ∧ Y ⊆ Y' ∧
      (D.singles k X' Y').card ≤ (D.singles k X Y).card ∧
      D.pressure X' Y' ≤ 974*(D.pressure X Y + (5*w+1)*T.card + 1) +
        (D.singles k X Y).card + (D.costly k).card + Aᶜ.card := by
  let L := D.active.powerset.filter fun S => ∃ T U V z f μ ν,
    D.Dispatch k (8*P) S T U V z f μ ν ∧ S.card ≤ w*T.card
  have mem {S T U V z f μ ν} (h : D.Dispatch k (8*P) S T U V z f μ ν)
      (hsize : S.card ≤ w*T.card) : S ∈ L :=
    mem_filter.mpr ⟨mem_powerset.mpr h.active,T,U,V,z,f,μ,ν,h,hsize⟩
  have empty : D.Dispatch k (8*P) ∅ ∅ ∅ ∅ D.z D.form (fun _ => D.out) (fun _ => D.out) := by
    constructor <;> simp [cover]
  obtain ⟨S,hS,hmax⟩ := exists_max_image L Finset.card ⟨_,mem empty (by simp)⟩
  obtain ⟨T,U,V,z,f,μ,ν,h,hsize⟩ := (mem_filter.mp hS).2
  let B := X ∪ (S ∪ T)
  let M := Y ∪ (U ∪ V)
  have hr : D.Fortified k P B M := a.shrink subset_union_left subset_union_left
  have hu : D.Rules (8*P) B M :=
    ⟨a.standard,a.aligned,fun g => (a.bound g).trans (by omega),hr.wide.full⟩
  obtain ⟨W,hW,hw⟩ := bonus_set hu k
  have maximal : ∀ {T' α H Z G μ' ν' b}, D.Dispatch k (8*P) T' {α} H Z (fun _ => b) G μ' ν' →
      T'.card ≤ w → Disjoint B (T' ∪ {α}) → Disjoint M (H ∪ Z) → T'.card = 0 := by
    intro T' α H Z G μ' ν' b h' hw hd hg
    obtain ⟨z',f',m',n',hv⟩ := h.combine h' (hd.mono_left subset_union_right)
      (hg.mono_left subset_union_right)
    have h₂ : Disjoint S T' :=
      hd.mono (subset_union_left.trans subset_union_right) subset_union_left
    have h₃ : Disjoint T ({α} : Finset _) :=
      hd.mono (subset_union_right.trans subset_union_right) subset_union_right
    have h₁ := hmax _ (mem hv (by
      rw [card_union_of_disjoint h₂,card_union_of_disjoint h₃,card_singleton,Nat.mul_add,Nat.mul_one]
      exact Nat.add_le_add hsize hw))
    rw [card_union_of_disjoint h₂] at h₁
    omega
  refine ⟨_,_,_,_,_,_,_,_,B,M ∪ W,h,⟨hr.shrink le_rfl subset_union_left,?_⟩,
    ⟨M,W,rfl,hr.toRegular,hw,maximal⟩,subset_union_left,subset_union_left.trans subset_union_left,
    card_le_card (singles_sub subset_union_left (subset_union_left.trans subset_union_left)),?_⟩
  · intro T' b U' V' F p
    obtain ⟨α,Z,H,G,μ',ν',h',hd,hg⟩ := p.offer hr.toRegular hP hr.heavy hw
    have := maximal h' (p.four.le.trans hw') hd hg
    have := p.four
    omega
  have h₁ := hW.trans (D.keys_card _ _ _)
  have h₂ : D.pressure B M ≤ D.pressure X Y + (5*w+1)*T.card := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    have := card_union_le X (S ∪ T)
    have := card_union_le Y (U ∪ V)
    have := card_union_le S T
    have := card_union_le U V
    have := h.cost
    unfold pressure B M
    omega
  have h₃ : (D.singles k B M).card ≤ (D.singles k X Y).card :=
    card_le_card (singles_sub subset_union_left subset_union_left)
  have := card_union_le M W
  unfold pressure at *
  omega

theorem Fortified.dispatch (a : D.Fortified k P X Y) (hP : 1 ≤ P) :
    ∃ S T U V z f μ ν X' Y', D.Dispatch k (8*P) S T U V z f μ ν ∧
      D.ClearQuads k P X' Y' ∧
      (D.singles k X' Y').card ≤ (D.singles k X Y).card ∧
      D.pressure X' Y' ≤ 974*(D.pressure X Y + 26*T.card + 1) +
        (D.singles k X Y).card + (D.costly k).card + Aᶜ.card := by
  obtain ⟨S,T,U,V,z,f,μ,ν,X',Y',h,hc,_,_,_,hs,hp⟩ := a.dispatch_saturated hP 5 (by decide)
  exact ⟨_,_,_,_,_,_,_,_,_,_,h,hc,hs,hp⟩

end QGCT.Quantum.Residual.Frame
