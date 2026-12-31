module

public import QGCT.Gap.GuardXorFirst

/-!
# The third ordinary loss cannot hide a negative transition

An exit of the two readers lies before the inverter. If
it is a loss only for the opposite setting, follow the
positive change at the appropriate corner. A monotone
intermediate signal changing there is constant on the
opposite slice, so the new exit cannot be a fourth loss
on that slice.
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

namespace Apex

variable {u v z : Wire (r+1)} {s : BitString r}



variable {d e f : Node (r+1)}

theorem flat_across (hw : Monotone w) (hs : Pulse false (corner r c) w) :
    Flat (Xor.pin (!c)) w := by
  suffices h : ∀ s, w (Xor.pin (!c) s) = !c from fun s => (h s).trans (h _).symm
  intro s
  cases c with
  | false =>
    have he := hw (pin_mono (c:=true) le_rfl (above_corner s))
    rw [hs.2] at he
    exact le_antisymm (Bool.le_true _) he
  | true =>
    have he := hw (pin_mono (c:=false) le_rfl (below_corner s))
    rw [hs.1] at he
    exact le_antisymm he (Bool.false_le _)

theorem either_loss (hm : f ∈ nodes p) (hf : ¬Static f.out) (hr : f.reads w)
    (hs : ∃ b, Flat (Xor.pin b) w) (c : Bool) : f ∈ old p c ∨ f ∈ old p (!c) := by
  obtain ⟨b,hb⟩ := hs
  have he : f ∈ old p b := loses hm hf hr hb
  cases b <;> cases c <;> simp only [Bool.not_true,Bool.not_false] <;> first | exact Or.inl he | exact Or.inr he

def Good (s : BitString r) (c : Bool) (d : Node (r+1)) :=
  ¬Pulse true s d.out ∨ Pulse false (corner r c) d.out

theorem Anchors.third (H : Anchors p z g) (hs : g s = true)
    (hd : First p d) (he : First p e) (hne : d.out ≠ e.out)
    (hc : (old p (!c)).card ≤ 3) :
    ∃ f ∈ old p c, f.out ≠ d.out ∧ f.out ≠ e.out ∧ Good s c f := by
  obtain ⟨_,_,q,hq,hsub,hz⟩ := H.toLone.prefix
  let E : Pool (r+1) := {source 0,d.out,e.out}
  have hi : source 0 ∈ E := Set.mem_insert _ _
  have ha : ∀ u ∈ E, ∃ b, Flat (Xor.pin b) u := by
    intro u hu
    simp only [E,Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl|rfl|rfl
    · exact ⟨_,Xor.source_flat c⟩
    · exact hd.side
    exact he.side
  have hn : Bool.not ∘ z ∉ E := by
    intro h
    obtain ⟨b,hb⟩ := ha _ h
    exact H.before_live b hb
  obtain ⟨f,hf,hcross⟩ := positive_exit hi (by simp [hq]) hz hn (H.before hs)
  have hm := monotone_of_none hq (present hf)
  obtain ⟨u,hu,hr,_⟩ := hcross.via
  have hfd : f.out ≠ d.out := fun h => hcross.fresh (by simp [E,h])
  have hfe : f.out ≠ e.out := fun h => hcross.fresh (by simp [E,h])
  rcases either_loss (hsub hf) hcross.pulse.live hr (ha _ hu) c with hc'|hc'
  · exact ⟨f,hc',hfd,hfe,Or.inl (fun h => h.negative hm)⟩
  have heq := hd.exhaust he hne hc' hfd hfe hc
  have hz' : balancedLift g ∉ insert f.out E := by
    intro h
    rcases Set.mem_insert_iff.mp h with hh|hh
    · have hn : Pulse true s (balancedLift g) := by rw [← hs]; exact lifted _ _
      rw [hh] at hn
      exact hn.negative hm
    obtain ⟨b,hb⟩ := ha _ hh
    have hl : ¬Static g := by
      rintro ⟨t,ht⟩
      have h₀ := H.vanish false
      rw [ht] at h₀ hs
      exact Bool.noConfusion (h₀.symm.trans hs)
    exact Xor.output_live hl b hb
  obtain ⟨a,hm',hex⟩ := positive_exit (Set.mem_insert_of_mem _ hi)
    (fun _ h => H.toLone.no_up h) H.out hz' (H.positive c)
  obtain ⟨v,hv,hread,hmove⟩ := hex.via
  have hs' : ∃ b, Flat (Xor.pin b) v := by
    rcases Set.mem_insert_iff.mp hv with rfl|hv
    · exact ⟨_,flat_across hm hmove⟩
    exact ha _ hv
  rcases either_loss hm' hex.pulse.live hread hs' c with hc''|hc''
  · exact ⟨a,hc'',fun h => hex.fresh (by simp [h,E]),fun h => hex.fresh (by simp [h,E]),
      Or.inr hex.pulse⟩
  rw [heq] at hc''
  simp only [mem_insert,mem_singleton] at hc''
  apply (hex.fresh _).elim
  rcases hc'' with rfl|rfl|rfl <;> simp [E]

theorem ordinary (H : Anchors p z g) (hs : g s = true) (hg : ¬Static g)
    (hk : k ≤ baseline g ∅ + 3) (c : Bool) :
    (old p c).card = 3 ∧ ∀ f ∈ old p c, Good s c f := by
  have hc := old_le hg H.out hk
  obtain ⟨d,e,hd,he,hne⟩ := H.pair hg
  obtain ⟨f,hf,hfd,hfe,hh⟩ := H.third hs hd he hne (hc (!c))
  rw [hd.exhaust he hne hf hfd hfe (hc c)]
  constructor
  · simp [ne_of_apply_ne Node.out hne,ne_of_apply_ne Node.out hfd,ne_of_apply_ne Node.out hfe]
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · exact hh
  · exact Or.inl (hd.upward _)
  exact Or.inl (he.upward _)

end Apex


end Toggle

end QGCT.Gap.PairTests.Isolation.Guard
