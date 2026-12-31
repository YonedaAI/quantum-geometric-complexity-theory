module

public import QGCT.Gap.IsolationGate

/-!
# Composing raw detector simulations

Every virtual output merge has both operands fixed on
the rejected set. Its orientation is immaterial. All
other vertices respect the original raw-polarity budget.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Certificate

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z : Wire n}
  {A U V : Finset (Wire n)} {a : BitString n} {p : Program signature n k}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {b : BitString r}
  {W B : Finset (Wire r)} {q : Program signature r m}

variable {ρ : Slice n r} {q' : Program signature r k} {u v w : Wire r}
  {G : Finset (Wire n)} {F : Bool → Bool → Bool}


local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

variable {c d : ℕ} {T : Diagram D A}

def Supported (ρ : Slice n r) (D : BitString n → Prop) := ∀ s, ρ.dark s → D (ρ.map s)

theorem Supported.cold (h : Supported ρ D) (hx : Dark D x) : ρ.Cold x :=
  fun _ hs => (hx _ (h _ hs)).trans (hx _ (h _ ρ.zero)).symm

theorem Realizes.step (h : Realizes ρ A b G c d) (hs : Supported ρ D) (hg : z ∈ T.gates)
    (he : ∀ w ∈ T.args z, w ∈ base n ∪ G) :
    Realizes ρ A b (insert z G) (c + toll ρ T.scheme z + charged ρ A z) (d + toll ρ T.scheme z) := by
  obtain ⟨x,y,_,ha,hh,_,hf⟩ := T.valid _ hg
  have hx := he x (by simp [ha])
  have hy := he y (by simp [ha])
  have ht : toll ρ T.scheme z = gateFee ρ z x y := by
    simp [toll,gateFee,Diagram.scheme,ha]
  rw [ht]
  rcases hf with hp|⟨_,hx',hy'⟩
  · exact h.physical hp hx hy hh.dep
  have hc : ρ.Cold z := by
    intro s h
    exact by_contra fun hn => (hh.dep _ _ hn).elim (fun hx => hx (hs.cold hx' s h))
      (fun hy => hy (hs.cold hy' s h))
  have hn : ¬ (ρ.Live x ∧ ρ.Live y) := fun hp => hp.1 (hs.cold hx')
  obtain ⟨m,q,W,hm,hb,hb'⟩ := h
  exact ⟨_,q,_,hm.skip hc (hm.save hx hy hh.dep hn hc),by omega,by omega⟩

theorem closed (T : Diagram D A) (h : G ⊆ T.gates) (hs : Supported ρ D)
    (hp : ∀ i, source i ∘ shift a ∈ A) (hq : Aligned ρ a b)
    (hc : ∀ z ∈ G, ∀ w ∈ T.args z, w ∈ base n ∪ G) :
    Realizes ρ A b G (ρ.hidden.card + (∑ x ∈ base n, charged ρ A x) +
      ∑ z ∈ G, (toll ρ T.scheme z + charged ρ A z))
      (ρ.hidden.card + ∑ z ∈ G, toll ρ T.scheme z) := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    rcases G.eq_empty_or_nonempty with rfl|he
    · rw [sum_empty,sum_empty]; exact initial hp hq
    obtain ⟨z,hz,hm⟩ := G.exists_max_image T.rank he
    have hh (x) (hx : x ∈ G) (w) (hw : w ∈ T.args x) : w ∈ base n ∪ G.erase z := by
      have hn : w ≠ z := fun he => (T.lower (h hx) hw).not_ge
        ((hm _ hx).trans (congrArg T.rank he.symm).le)
      exact mem_union.mpr ((mem_union.mp (hc _ hx _ hw)).imp_right
        (fun ha => mem_erase.mpr ⟨hn,ha⟩))
    have hr := ih (G.erase z) (erase_ssubset hz) ((erase_subset _ _).trans h)
      (fun x hx => hh x (mem_erase.mp hx).2)
    have ha := hr.step (T:=T) hs (h hz) (hh z hz)
    rwa [insert_erase hz,Nat.add_assoc _ (toll ρ T.scheme z),Nat.add_assoc,
      sum_erase_add _ _ hz,Nat.add_assoc ρ.hidden.card _ (toll ρ T.scheme z),sum_erase_add _ _ hz] at ha

theorem monitor (T : Diagram D A) (hs : Supported ρ D)
    (hp : ∀ i, source i ∘ shift a ∈ A) (hq : Aligned ρ a b) :
    Realizes ρ A b T.gates
      (ρ.hidden.card + (∑ z ∈ T.scheme.gates, toll ρ T.scheme z) + liveFee ρ A T.scheme)
      (ρ.hidden.card + ∑ z ∈ T.scheme.gates, toll ρ T.scheme z) := by
  have hr := closed T Finset.Subset.rfl hs hp hq (fun _ hz _ hw => T.source hz hw)
  rw [sum_add_distrib] at hr
  rw [liveFee_split]
  convert hr using 1
  change ρ.hidden.card + (∑ z ∈ T.gates, toll ρ T.scheme z) +
      ((∑ x ∈ base n, charged ρ A x) + ∑ x ∈ T.gates, charged ρ A x) = _
  omega
  rfl

theorem detector_live (T : Diagram D A) (hs : Supported ρ D)
    (hp : ∀ i, source i ∘ shift a ∈ A) (hq : Aligned ρ a b)
    (hf : f ∈ T.scheme.all) (he : f ∘ ρ.map = g)
    (hd : ∀ s, ρ.dark s ↔ g s = false) (ha : ∃ s, g s = true) :
    ∃ c d, Precise b g c d ∧ c + 1 ≤ ρ.hidden.card +
      (∑ z ∈ T.scheme.gates, toll ρ T.scheme z) + liveFee ρ A T.scheme ∧
      d + 1 ≤ ρ.hidden.card + ∑ z ∈ T.scheme.gates, toll ρ T.scheme z := by
  obtain ⟨m,q,W,hm,hb,hb'⟩ := monitor T hs hp hq
  have hh (s) (h : ρ.dark s) : f (ρ.map s) = false := (congrFun he s).trans ((hd s).mp h)
  have hc : ρ.Cold f := fun s h => (hh _ h).trans (hh _ ρ.zero).symm
  have hu : alarm W = g := by
    apply Fits.exact
    refine ⟨fun s hs' => by simp [alarm,hm.safe _ ((hd s).mpr hs')],?_⟩
    intro s h
    apply decide_eq_true
    intro he'
    have hz := (hm.calm _ hf hc s he').trans (hh _ ρ.zero)
    exact Bool.eq_false_iff.mp hz ((congrFun he s).trans h)
  obtain ⟨s,hs⟩ := ha
  have hn : W.Nonempty := by
    apply ne_empty_iff_nonempty.mp
    intro h
    simp [← hu,alarm,h,DetectorsQuiet] at hs
  have hw := card_pos.mpr hn
  exact ⟨m + W.card - 1,q.cost bcost + W.card - 1,⟨m,q,W,hn,hm.stock,hu,by omega,by omega⟩,
    by omega,by omega⟩

theorem detector (T : Diagram D A) (hs : Supported ρ D)
    (hp : ∀ i, source i ∘ shift a ∈ A) (hq : Aligned ρ a b)
    (hf : f ∈ T.scheme.all) (he : f ∘ ρ.map = g)
    (hd : ∀ s, ρ.dark s ↔ g s = false) (ha : ∃ s, g s = true) :
    ∃ c d, Precise b g c d ∧ c + 1 ≤ ρ.hidden.card +
      (∑ z ∈ T.scheme.gates, toll ρ T.scheme z) + fee A T.scheme ∧
      d + 1 ≤ ρ.hidden.card + ∑ z ∈ T.scheme.gates, toll ρ T.scheme z := by
  obtain ⟨c,d,hc,hb,hd⟩ := detector_live T hs hp hq hf he hd ha
  exact ⟨_,_,hc,hb.trans (Nat.add_le_add_left (liveFee_le _ _ _) _),hd⟩

end QGCT.Gap.PairTests.Isolation.Certificate
