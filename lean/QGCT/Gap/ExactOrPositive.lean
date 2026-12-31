module

public import QGCT.Gap.ExactOrAccounting

/-!
# Recovering an ordinary program at separate gate budgets

Both orientation policies use one compiler. Each inversion
consumes an actual token. Only signed readout may require
one final complement.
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

theorem close (h : G ⊆ P.gates) (hs : Actual P A)
    (hp : ∀ i, source i ∘ shift A.offset ∈ A) (hq : Aligned (cofactor e g hg p) A.offset b)
    (hc : ∀ z ∈ G, ∀ w ∈ P.args z, w ∈ base n ∪ G) :
    let ρ := cofactor e g hg p
    Budget P A ρ b G ((∑ x ∈ base n, A.due ρ x) + ∑ z ∈ G, A.due ρ z)
      ((alerts P A ρ).card + ∑ z ∈ G, charge P A ρ z) := by
  dsimp only
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    rcases G.eq_empty_or_nonempty with rfl|he
    · rw [sum_empty,sum_empty]; exact start hp hq
    obtain ⟨z,hz,hm⟩ := G.exists_max_image P.rank he
    have hh (x) (hx : x ∈ G) (w) (hw : w ∈ P.args x) : w ∈ base n ∪ G.erase z := by
      have hn : w ≠ z := fun he => (P.lower (h hx) hw).not_ge
        ((hm _ hx).trans (congrArg P.rank he.symm).le)
      exact mem_union.mpr ((mem_union.mp (hc _ hx _ hw)).imp_right
        (fun ha => mem_erase.mpr ⟨hn,ha⟩))
    have hr := ih (G.erase z) (erase_ssubset hz) ((erase_subset _ _).trans h)
      (fun x hx => hh x (mem_erase.mp hx).2)
    have ha := hr.step hs (h hz) (hh z hz)
    rwa [insert_erase hz,Nat.add_assoc,
      sum_erase_add _ _ hz,Nat.add_assoc _ _ (charge P A _ z),sum_erase_add _ _ hz] at ha

theorem watch (hs : Actual P A) (hp : ∀ i, source i ∘ shift A.offset ∈ A)
    (hq : Aligned (cofactor e g hg p) A.offset b) :
    let ρ := cofactor e g hg p
    Budget P A ρ b P.gates
      (A.fees ρ P)
      ((alerts P A ρ).card + ∑ z ∈ P.gates, charge P A ρ z) := by
  have hr := close Finset.Subset.rfl hs hp hq (fun _ hz _ hw => P.source hz hw)
  dsimp only at hr ⊢
  rw [Book.fees_split]
  exact hr

theorem read_allowed (A : Book n) (hn : W.Nonempty) (hs : ∀ w ∈ W, Stock b Q w)
    (hl : ∀ w ∈ W, A.Allows (w (ground r))) :
    ∃ k, ∃ Q' : Program signature r k, Stock b Q' (alarm W) ∧
      k + Q.cost bcost ≤ m + Q'.cost bcost + A.mixed.toNat ∧
      Q'.cost bcost + 1 ≤ Q.cost bcost + W.card := by
  cases he : A.mixed with
  | true =>
    obtain ⟨k,Q',hq,_,hc,hd⟩ := readout_paid hn hs
    exact ⟨k,Q',hq,hd,hc⟩
  | false =>
    have h (w) (hw : w ∈ W) : w (ground r) = false :=
      (hl w hw).resolve_right (by simp [he])
    obtain ⟨k,Q',_,hq,_,hc,hd⟩ := aggregate_paid hn hs h
    rw [show polar false W = alarm W by funext s; simp [polar]] at hq
    exact ⟨k,Q',hq,hd,hc⟩

theorem read_positive (h : Watch P A (cofactor e g hg p) b Q W P.gates)
    (hf : f ∈ P.all) (hf' : f ∈ A) (hl : A.tag f = f) (hm : Sections e f g)
    (hr : seven p = false) :
    ∃ k, ∃ Q' : Program signature r k, ∃ u : Wire r,
      u ∘ shift b ∈ available interpretation Q' ∧ Covers e f g p u ∧
      k + Q.cost bcost ≤ m + Q'.cost bcost + A.mixed.toNat ∧
      Q'.cost bcost + 1 ≤ Q.cost bcost + W.card := by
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
  obtain ⟨k,Q',⟨u,hv,hv'⟩,hk,hc⟩ := read_allowed A hn h.stock h.low
  have he : alarm W ∘ shift b = u := by
    rw [← hv']
    funext s
    simp [shift_cancel]
  exact ⟨_,Q',alarm W,he.symm ▸ hv,hu,hk,hc⟩

theorem positive_refund (ht : P.Trimmed f) (hs : Actual P A) (hf : f ∈ A)
    (hl : A.tag f = f)
    (hp : ∀ i, source i ∘ shift A.offset ∈ A) (hq : Aligned (cofactor e g hg p) A.offset b)
    (hr : seven p = false) (hm : Sections e f g) :
    let ρ := cofactor e g hg p
    ∃ k, ∃ Q : Program signature r k, ∃ u : Wire r,
      u ∘ shift b ∈ available interpretation Q ∧ Covers e f g p u ∧
      k ≤ Q.cost bcost + A.fees ρ P + A.mixed.toNat ∧
      Q.cost bcost + 7 + positive P A ρ ≤ P.gates.card := by
  obtain ⟨m,Q,W,hw,hb,hd⟩ := watch hs hp hq
  obtain ⟨k,Q',u,hv,hu,hk,hc⟩ := read_positive hw ht.output hf hl hm hr
  have h := accounting A hg ht hm p
  dsimp only at h ⊢
  exact ⟨_,Q',u,hv,hu,by omega,by omega⟩
end QGCT.Gap.PairTests.Isolation.ExactOr
