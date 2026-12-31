module

public import QGCT.Gap.ExactOrRaw

/-!
# Refunding eleven binary gates without any new NOT gates

A pinning using only positive alarms needs no sign
conversion. A signed readout can pay its single negation
from an unused cold polarity. All three budgets hold
for the same recovered program.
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

variable {t : Program signature n k}

theorem diagram_refund (hs : Actual P A) (ht : P.Trimmed f)
    (hp : ∀ i, source i ∘ shift A.offset ∈ A) (hf : f ∈ A)
    (ha₀ : A.offset = install e (ground 7) b) (hm : A.mixed = false)
    (ha : Sections e f g) :
    ∃ p, seven p = false ∧ ∃ j, ∃ Q : Program signature r j, ∃ u : Wire r,
      u ∘ shift b ∈ available interpretation Q ∧ Covers e f g p u ∧
      j ≤ Q.cost bcost + A.tokens.card ∧ Q.cost bcost + 11 ≤ P.gates.card := by
  have hl := A.tag_low ha.visible.zero ha.nonbase
  have hu := Book.usesBlock hs hp ha₀
  have hg : g (ground r) = false := ha.visible.starting
  have hq (p) : Aligned (cofactor e g hg p) A.offset b := by intro j; simp [cofactor,ha₀]
  by_contra hh
  apply impossible (hg:=hg) hu ht ha.visible
  constructor
  · intro p hr hd
    by_contra hn
    obtain ⟨j,Q,u,hQ,hc,hb,hg⟩ := signed_refund ht hs hf hl hp (hq p) hr ha hn
    exact hh ⟨p,hr,j,Q,u,hQ,hc,hb,by omega⟩
  intro p hr
  by_contra! hn
  obtain ⟨j,Q,u,hQ,hc,hb,hd⟩ := positive_refund ht hs hf hl hp (hq p) hr ha
  have := A.fees_le (cofactor e g hg p) P
  rw [hm,Bool.toNat_false] at hb
  exact hh ⟨p,hr,j,Q,u,hQ,hc,by omega,by omega⟩

theorem shifted_refund (ha : Sections e f g)
    (ht : f ∘ shift (install e (ground 7) b) ∈ available interpretation t) :
    ∃ p, seven p = false ∧ ∃ j, ∃ Q : Program signature r j, ∃ u : Wire r,
      u ∘ shift b ∈ available interpretation Q ∧ Covers e f g p u ∧
      j + 11 ≤ k ∧ Q.cost bcost + 11 ≤ t.cost bcost ∧ Q.cost notCost ≤ t.cost notCost := by
  let a₀ := install e (ground 7) b
  let A : Book n := ⟨palette a₀ t,a₀,tokens a₀ t,false⟩
  have hp (i) : source i ∘ shift A.offset ∈ A := primary t a₀ i
  have hf : f ∈ A := by
    have he : (f ∘ shift a₀) ∘ shift a₀ = f := by funext s; simp [shift_cancel]
    exact he ▸ in_palette a₀ ht
  obtain ⟨P,hP,hc⟩ := made (A:=A) (t:=t) Finset.Subset.rfl Finset.Subset.rfl
  have hh := (hP _ hf).resolve_left ha.nonstatic
  rw [A.tag_low ha.visible.zero ha.nonbase] at hh
  obtain ⟨T,hT,hc'⟩ := P.trim hh
  have hu : (Drawing.scheme T).Trimmed f := ⟨hT.output,hT.used⟩
  obtain ⟨p,hr,j,Q,u,hQ,hs,hb,hd⟩ := diagram_refund (Drawing.actual T) hu hp hf
    (b:=b) rfl rfl ha
  have hm : A.tokens.card ≤ t.cost notCost := tokens_le a₀ t
  have hv : (Drawing.scheme T).gates.card ≤ t.cost bcost := hc'.trans hc
  have hq := Q.cost_binaryCost_add_notCost.le.trans Q.cost_nonconstantCost_le
  have ht := t.cost_binaryCost_add_notCost.le.trans t.cost_nonconstantCost_le
  exact ⟨p,hr,_,Q,u,hQ,hs,by omega,by omega,by omega⟩

theorem shift_install (e : Vertex ⊕ Fin r ≃ Fin n) (a s : BitString r) (p : Row) :
    shift (install e (ground 7) a) (install e p s) = install e p (shift a s) := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j <;> simp [shift,ground]

theorem extract (h₀ : ∃ a, ∀ p, f (install e p a) = seven p)
    (h₁ : ∀ p, seven p = false → ∃ s, f (install e p s) = true)
    (ht : f ∈ available interpretation t) :
    ∃ p, seven p = false ∧ ∃ j, ∃ Q : Program signature r j, ∃ u : Wire r,
      u ∈ available interpretation Q ∧ Covers e f (outside e f) p u ∧
      j + 11 ≤ k ∧ Q.cost bcost + 11 ≤ t.cost bcost ∧ Q.cost notCost ≤ t.cost notCost := by
  obtain ⟨a,ha⟩ := h₀
  let f' := f ∘ shift (install e (ground 7) a)
  have he (p) (s) : f' (install e p s) = f (install e p (shift a s)) := by
    simp [f',shift_install]
  have hm : Sections e f' (outside e f') := by
    apply Sections.of_outside
    · intro p
      rw [he,show shift a (ground r) = a by funext i; simp [shift,ground]]
      exact ha p
    intro p hr
    obtain ⟨s,hs⟩ := h₁ p hr
    exact ⟨shift a s,by rw [he,shift_cancel,hs]⟩
  have hh : f' ∘ shift (install e (ground 7) a) ∈ available interpretation t := by
    rwa [show f' ∘ shift (install e (ground 7) a) = f by funext s; simp [f',shift_cancel]]
  obtain ⟨p,hr,j,Q,u,hQ,hc,hb⟩ := shifted_refund hm hh
  refine ⟨p,hr,j,Q,u ∘ shift a,hQ,⟨?_,?_⟩,hb⟩
  · intro s hs
    apply hc.dark
    apply outside_low.mpr
    intro q
    rw [he,shift_cancel,outside_low.mp hs q]
  intro s hs
  apply hc.lit
  rw [he,shift_cancel,hs]

theorem recover_joint (hg : ¬ Static g) (ht : joined e g ∈ available interpretation t) :
    ∃ j, ∃ Q : Program signature r j, g ∈ available interpretation Q ∧
      j + 11 ≤ k ∧ Q.cost bcost + 11 ≤ t.cost bcost ∧ Q.cost notCost ≤ t.cost notCost := by
  obtain ⟨a,ha⟩ := nonstatic_values hg false
  obtain ⟨b,hb⟩ := nonstatic_values hg true
  have h₀ (p) : joined e g (install e p a) = seven p := by simp [ha]
  have h₁ (p) : joined e g (install e p b) = true := by simp [hb]
  obtain ⟨p,_,j,Q,u,hQ,hc,hk⟩ := extract ⟨a,h₀⟩ (fun p _ => ⟨b,h₁ p⟩) ht
  have he : g = u := by
    funext s
    cases hs : g s
    · exact (hc.dark _ (outside_low.mpr (fun q => by simp [hs]))).symm
    exact (hc.lit _ (by simp [hs])).symm
  exact ⟨j,Q,he.symm ▸ hQ,hk⟩

theorem recover (hg : ¬ Static g) (ht : joined e g ∈ available interpretation t) :
    ∃ j, ∃ Q : Program signature r j, g ∈ available interpretation Q ∧
      j + 11 ≤ k ∧ Q.cost bcost + 11 ≤ t.cost bcost := by
  obtain ⟨j,Q,hQ,hb,hc,_⟩ := recover_joint hg ht
  exact ⟨j,Q,hQ,hb,hc⟩
end QGCT.Gap.PairTests.Isolation.ExactOr
