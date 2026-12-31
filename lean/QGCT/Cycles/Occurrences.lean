module

public import QGCT.Cycles.SparsePrice

/-!
# Counting the retained tracks and events by literal incidences
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Checks

variable {V Q : Type*}
variable {R : Rules α V Q} {b : V → Bool} {q r : Q} {v : V} {c e t : Bool}
  {x : Rail V Q} {d : Option V}

open Contract
variable [Fintype V] [Fintype Q]

abbrev Incident (R : Rules α V Q) (q : Q) := {v : V // R.accepts q v≠none}

def occurrences (R : Rules α V Q) := ∑ q, Fintype.card (Incident R q)

abbrev Ports (R : Rules α V Q) :=
  (V × Bool) ⊕ (Q × Bool) ⊕ ((Σ q, Incident R q) × Bool)

def openPort (R : Rules α V Q) : Ports R → Used R
  | .inl (v,t) => ⟨branch v t,trivial⟩
  | .inr (.inl (q,t)) => ⟨port q none t,trivial⟩
  | .inr (.inr (⟨q,v⟩,t)) => ⟨port q (some v.val) t,v.property⟩

omit [Fintype V] [Fintype Q] in
theorem openPort_surjective (R : Rules α V Q) : Function.Surjective (openPort R) := by
  rintro ⟨⟨v,t⟩|⟨q,_|v,t⟩,h⟩
  · exact ⟨.inl (v,t),rfl⟩
  · exact ⟨.inr (.inl (q,t)),rfl⟩
  exact ⟨.inr (.inr (⟨q,⟨v,h⟩⟩,t)),rfl⟩

theorem used_bound (R : Rules α V Q) :
    Fintype.card (Used R) ≤ 2*Fintype.card V+2*Fintype.card Q+2*occurrences R := by
  have h := Fintype.card_le_of_surjective (openPort R) (openPort_surjective R)
  simp only [Ports,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_sigma] at h
  unfold occurrences
  omega

def touch (R : Rules α V Q) (q : Q) (c : Bool) : Incident R q × Bool → Rail V Q
  | (v,false) => branch v.val (!(R.accepts q v.val).getD false)
  | (v,true) => port q (some v.val) c

omit [Fintype V] [Fintype Q] in
theorem tap_touch {y : Rail V Q} (hx : y≠x)
    (he : (tap R q c).key y=(tap R q c).key x) :
    ∃ p, touch R q c p=x := by
  have ht : (tap R q c).tag ∅ y=(tap R q c).tag ∅ x := by simp [Stage.tag,he]
  rcases x with ⟨v,t⟩|⟨r,d,t⟩
  · rcases tap_into_branch (v:=v) (e:=t) ht with h | ⟨_,hh⟩
    · exact (hx h).elim
    exact ⟨(⟨v,by simp [hh]⟩,false),by simp [touch,hh,branch]⟩
  have hs : ¬ (r≠q ∨ t≠c ∨ d=none ∨ ∃ w, d=some w ∧ R.accepts q w=none) :=
    fun h => hx (tap_still h ht)
  push Not at hs
  obtain ⟨rfl,rfl,hd,hw⟩ := hs
  cases d with
  | none => exact (hd rfl).elim
  | some v => exact ⟨(⟨v,hw v rfl⟩,true),rfl⟩

omit [Fintype V] [Fintype Q] in
theorem event_witness {X : Type*} [Fintype X] [DecidableEq X] {g : Stage α X} {x : X}
    (h : x∈events g) : ∃ y, g.key y=g.key x ∧ y≠x := (mem_filter.mp h).2

theorem tap_events (R : Rules α V Q) (q : Q) (c : Bool) :
    #(events (project (retained R) (tap R q c))) ≤ 2*Fintype.card (Incident R q) := by
  let D := events (project (retained R) (tap R q c))
  have hs : D.image Subtype.val ⊆ univ.image (touch R q c) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨y,he,hn⟩ := event_witness hz
    obtain ⟨p,hp⟩ := tap_touch (fun h => hn (Subtype.ext h)) ((project_key _ _).mp he)
    exact mem_image.mpr ⟨p,mem_univ _,hp⟩
  have hh := (card_le_card hs).trans card_image_le
  rw [card_image_of_injective _ Subtype.val_injective,card_univ,Fintype.card_prod,
    Fintype.card_bool,mul_comm] at hh
  exact hh

end Checks

end Switching

end QGCT.Cycles
