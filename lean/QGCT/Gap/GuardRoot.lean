module

public import QGCT.Gap.GuardTail

/-!
# Readout preserving the negative-row computation

The nonempty low group uses OR gates. A nonempty
high group is combined by AND and negated once.
The appended circuit keeps every earlier signal.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open Certificate ExactOr
open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z u v w : Wire n}
  {A : Book n} {G : Finset (Wire n)} {ρ σ : Slice n r}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {hg : g (ground r) = false}
  {R : BitString r → Prop} {a b : BitString r} {p q : Row} {i j l : Vertex}

variable {Q : Program signature r m} {Q' : Program signature r k}
  {W : Finset (Wire r)} {d c : ℕ} {F : Bool → Bool → Bool}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost


variable {T : Scheme D} {L : Finset (Wire n)}

theorem read_keep (A : Book n) (hu : W.Nonempty) (h : ∀ u ∈ W, Stock b Q u)
    (hl : ∀ u ∈ W, A.Allows (u (ground r))) :
    ∃ j, ∃ V : Program signature r j, available interpretation Q ⊆ available interpretation V ∧
      Stock b V (alarm W) ∧ j + Q.cost bcost ≤ m + V.cost bcost + A.mixed.toNat ∧
      V.cost bcost + 1 ≤ Q.cost bcost + W.card := by
  let Z := fun u : Wire r => u (ground r) = true
  let H := W.filter Z
  let L := W.filter (fun u => ¬ Z u)
  have hH (u) (hu : u ∈ H) : u (ground r) = true := (mem_filter.mp hu).2
  have hL (u) (hu : u ∈ L) : u (ground r) = false := Bool.eq_false_iff.mpr (mem_filter.mp hu).2
  have hcard : H.card + L.card = W.card := card_filter_add_card_filter_not Z
  have he : H ∪ L = W := filter_union_filter_not_eq Z W
  have hh (u) (hu : u ∈ H) := h _ (mem_filter.mp hu).1
  have ht (u) (hu : u ∈ L) := h _ (mem_filter.mp hu).1
  rcases H.eq_empty_or_nonempty with h₀|hn
  · rw [h₀,empty_union] at he
    obtain ⟨i,V,hV,hs,_,hc,hu⟩ := aggregate_paid hu h (he ▸ hL)
    rw [show polar false W = alarm W by funext s; simp [polar]] at hs
    exact ⟨i,V,hV,hs,by omega,hc⟩
  have hm : A.mixed = true := by
    obtain ⟨u,hu⟩ := hn
    exact (hl u (mem_filter.mp hu).1).resolve_left (by simp [hH u hu])
  rw [hm,Bool.toNat_true]
  obtain ⟨i,V,hV,hs,_,hc,hu⟩ := aggregate_paid hn hh hH
  obtain ⟨U,hU,hs',hb⟩ := hs.flip
  rcases L.eq_empty_or_nonempty with h₀|hn'
  · rw [h₀,union_empty] at he
    rw [← he,show alarm H = Bool.not ∘ polar true H by funext s; simp [polar]]
    exact ⟨_,U,hV.trans hU,hs',by omega,by omega⟩
  obtain ⟨j,t,hq,hv,_,hj,hj'⟩ := aggregate_paid hn'
    (fun u hu => (ht u hu).mono (hV.trans hU)) hL
  obtain ⟨t',ht',hw,hw'⟩ := Stock.binary (Or.inr rfl) (hs'.mono hq) hv
  rw [← he,alarm_union,he]
  exact ⟨_,t',(hV.trans hU).trans (hq.trans ht'),hw,by omega,by omega⟩

theorem read_holds (h : Watch P A (cofactor e g hg p) b Q W P.gates)
    (hf : f ∈ P.all) (hf' : f ∈ A) (hl : A.tag f = f) (hm : Sections e f g)
    (hr : seven p = false) :
    ∃ j, ∃ V : Program signature r j, ∃ u : Wire r,
      u ∘ shift b ∈ available interpretation V ∧ Covers e f g p u ∧
      Holds (cofactor e g hg p) A b V P.all ∧
      j + Q.cost bcost ≤ m + V.cost bcost + A.mixed.toNat ∧
      V.cost bcost + 1 ≤ Q.cost bcost + W.card := by
  let ρ := cofactor e g hg p
  have hh (s) (hs : ρ.dark s) : f (ρ.map s) = false := (hm.visible.eq _ hs p).trans hr
  have hc : Good P A ρ f :=
    .low (fun s h => (hh _ h).trans (hh _ ρ.zero).symm) ⟨f,hf',hl,Or.inl (hh _ ρ.zero)⟩
  have hu : Covers e f g p (alarm W) := by
    refine ⟨fun s hs' => by simp [alarm,h.safe _ hs'],?_⟩
    intro s ht
    apply decide_eq_true
    intro he'
    have hz := (h.calm _ hf hc s he').trans (hh _ ρ.zero)
    exact Bool.eq_false_iff.mp hz ht
  obtain ⟨s,hs⟩ := hm.rise p hr
  have hn : W.Nonempty := by
    apply ne_empty_iff_nonempty.mp
    intro he
    have := hu.lit _ hs
    simp [alarm,he,DetectorsQuiet] at this
  obtain ⟨j,V,hV,⟨u,hv,hv'⟩,hk,hc⟩ := read_keep A hn h.stock h.low
  have he : alarm W ∘ shift b = u := by
    rw [← hv']
    funext s
    simp [shift_cancel]
  exact ⟨_,V,alarm W,he.symm ▸ hv,hu,(begin_hold h).mono hV,hk,hc⟩

theorem positive_all (hT : T.gates ⊆ P.gates) (hs : Actual P A)
    (ht : T.Trimmed f) (ha : Actual T A) (hf : f ∈ A) (hl : A.tag f = f)
    (hp : ∀ i, source i ∘ shift A.offset ∈ A) (hq : Aligned (cofactor e g hg p) A.offset b)
    (hr : seven p = false) (hm : Sections e f g) :
    let ρ := cofactor e g hg p
    ∃ j, ∃ Q : Program signature r j, ∃ u : Wire r,
      u ∘ shift b ∈ available interpretation Q ∧ Covers e f g p u ∧ Holds ρ A b Q P.all ∧
      j ≤ Q.cost bcost + A.fees ρ P + A.mixed.toNat ∧
      Q.cost bcost + 7 + positive T A ρ ≤ P.gates.card := by
  obtain ⟨m,Q,W,hw,hb,hd⟩ := watch ha hp hq
  obtain ⟨k,V,u,hv,hu,hs',hk,hc⟩ := read_holds hw ht.output hf hl hm hr
  obtain ⟨j,U,hU,hh,hj,hj'⟩ := hs'.rebuild hs hT
  have h := accounting A hg ht hm p
  dsimp only at h ⊢
  exact ⟨_,U,u,hU hv,hu,hh,by omega,by omega⟩

end QGCT.Gap.PairTests.Isolation.Guard
