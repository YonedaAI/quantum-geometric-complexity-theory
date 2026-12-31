module

public import QGCT.Gap.GuardRoot

/-!
# Refunding a seven-bit extension with side outputs

Make the loss comparison in the trimmed cone and
spend the tail budget on all remaining live signals.
The same pinning is used for the main output and the
entire collection of auxiliary outputs.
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

variable {t : Program signature n k}

theorem signed_all (hT : T.gates ⊆ P.gates) (hs : Actual P A)
    (ht : T.Trimmed f) (ha : Actual T A) (hf : f ∈ A)
    (hl : A.tag f = f) (hp : ∀ i, source i ∘ shift A.offset ∈ A)
    (hq : Aligned (cofactor e g hg p) A.offset b) (hr : seven p = false)
    (hm : Sections e f g) (hd : ¬SingleSign T A (cofactor e g hg p)) :
    let ρ := cofactor e g hg p
    ∃ j, ∃ Q : Program signature r j, ∃ u : Wire r,
      u ∘ shift b ∈ available interpretation Q ∧ Covers e f g p u ∧ Holds ρ A b Q P.all ∧
      j ≤ Q.cost bcost + A.tokens.card ∧ Q.cost bcost + 7 + ExactOr.signed T ρ ≤ P.gates.card := by
  obtain ⟨j,Q,u,hQ,hu,hh,hb,hc⟩ := positive_all (A:=A.signed) hT hs ht ha hf hl hp hq hr hm
  have hn : ¬SingleSign P A (cofactor e g hg p) :=
    fun h => hd (fun x hx => h x (all_sub hT hx))
  have hd' := double_refund hn
  have hv := signed_le ha hp (cofactor e g hg p)
  rw [show A.signed.mixed = true by rfl,Bool.toNat_true] at hb
  exact ⟨_,Q,u,hQ,hu,hh,by omega,by omega⟩

theorem diagram_all (hT : T.gates ⊆ P.gates) (hs : Actual P A)
    (ht : T.Trimmed f) (ha : Actual T A) (hp : ∀ i, source i ∘ shift A.offset ∈ A)
    (hf : f ∈ A) (ha₀ : A.offset = install e (ground 7) b)
    (hm : A.mixed = false) (h : Sections e f g) :
    ∃ p, seven p = false ∧ ∃ j, ∃ Q : Program signature r j, ∃ u : Wire r,
      u ∘ shift b ∈ available interpretation Q ∧ Covers e f g p u ∧
      Holds (cofactor e g h.visible.starting p) A b Q P.all ∧
      j ≤ Q.cost bcost + A.tokens.card ∧ Q.cost bcost + 11 ≤ P.gates.card := by
  have hl := A.tag_low h.visible.zero h.nonbase
  have hu := Book.usesBlock ha hp ha₀
  have hg : g (ground r) = false := h.visible.starting
  have hq (p) : Aligned (cofactor e g hg p) A.offset b := by intro j; simp [cofactor,ha₀]
  by_contra hh
  apply impossible (hg:=hg) hu ht h.visible
  constructor
  · intro p hr hd
    by_contra hn
    obtain ⟨j,Q,u,hQ,hc,hs',hb,hg⟩ := signed_all hT hs ht ha hf hl hp (hq p) hr h hn
    exact hh ⟨p,hr,j,Q,u,hQ,hc,hs',hb,by omega⟩
  intro p hr
  by_contra! hn
  obtain ⟨j,Q,u,hQ,hc,hs',hb,hd⟩ := positive_all hT hs ht ha hf hl hp (hq p) hr h
  have := A.fees_le (cofactor e g hg p) P
  rw [hm,Bool.toNat_false] at hb
  exact hh ⟨p,hr,j,Q,u,hQ,hc,hs',by omega,by omega⟩

theorem shifted_all (ha : Sections e f g)
    (ht : f ∘ shift (install e (ground 7) b) ∈ available interpretation t) :
    ∃ p, seven p = false ∧ ∃ j, ∃ Q : Program signature r j, ∃ u : Wire r,
      u ∘ shift b ∈ available interpretation Q ∧ Covers e f g p u ∧
      (∀ x, x ∘ shift (install e (ground 7) b) ∈ available interpretation t →
        (cofactor e g ha.visible.starting p).Live x →
        ∃ y ∈ available interpretation Q,
          ∀ s, g s = false → y (shift b s) = x (install e p s)) ∧
      j + 11 ≤ k ∧ Q.cost bcost + 11 ≤ t.cost bcost ∧ Q.cost notCost ≤ t.cost notCost := by
  let a₀ := install e (ground 7) b
  let A : Book n := ⟨palette a₀ t,a₀,tokens a₀ t,false⟩
  have hp (i) : source i ∘ shift A.offset ∈ A := primary t a₀ i
  have hw (x : Wire n) (hx : x ∘ shift a₀ ∈ available interpretation t) : x ∈ A := by
    have he : (x ∘ shift a₀) ∘ shift a₀ = x := by funext s; simp [shift_cancel]
    exact he ▸ in_palette a₀ hx
  have hf := hw _ ht
  obtain ⟨P,hP,hc⟩ := made (A:=A) (t:=t) Finset.Subset.rfl Finset.Subset.rfl
  have hh := (hP _ hf).resolve_left ha.nonstatic
  rw [A.tag_low ha.visible.zero ha.nonbase] at hh
  obtain ⟨T,hT,hc'⟩ := trim_sub P hh
  have hu : T.scheme.Trimmed f := ⟨hT.output,hT.used⟩
  obtain ⟨p,hr,j,Q,u,hQ,hs,hh,hb,hd⟩ :=
    diagram_all (T:=T.scheme) (P:=P.scheme) hc' P.actual hu T.actual hp hf (b:=b) rfl rfl ha
  have hm : A.tokens.card ≤ t.cost notCost := tokens_le a₀ t
  have hv : P.scheme.gates.card ≤ t.cost bcost := hc
  have hq := Q.cost_binaryCost_add_notCost.le.trans Q.cost_nonconstantCost_le
  have ht := t.cost_binaryCost_add_notCost.le.trans t.cost_nonconstantCost_le
  refine ⟨p,hr,_,Q,u,hQ,hs,?_,by omega,by omega,by omega⟩
  intro x hx hl
  have hx' := hw x hx
  have hn : ¬ Static x := by
    rintro ⟨c,rfl⟩
    exact hl (fun _ _ => rfl)
  have hy := (hP _ hx').resolve_left hn
  obtain ⟨v,⟨y,hy,hy'⟩,he⟩ := hh _ hy ((live_tag A).mpr hl) _ hx' rfl
  exact ⟨y,hy,fun s hs => (congrFun hy' s).trans (he s (quiet_flag.mpr hs))⟩

end QGCT.Gap.PairTests.Isolation.Guard
