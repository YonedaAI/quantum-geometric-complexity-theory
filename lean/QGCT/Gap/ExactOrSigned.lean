module

public import QGCT.Gap.ExactOrPositive

/-!
# A cold inversion pays for signed readout

When every orientation is permitted, the suppressed vertices
are exactly the cold ones. A mixed-parent cold gate is controlled
by its cold parent, so its ordinary signed loss is fully refunded.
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

theorem controls_cold (hd : Depends z x y) (hx : ρ.Cold x) (hz : ρ.Cold z) (hy : ρ.Live y) :
    Controls ρ x z := by
  unfold Slice.Live Slice.Cold at hy
  push Not at hy
  obtain ⟨s,hs,hn⟩ := hy
  intro t ht
  by_contra hh
  have hu := (hd _ _ hh).resolve_left (not_not.mpr ht)
  have hv := (hd t (ρ.map s) (fun h => hh (h.trans (hz s hs)))).resolve_left
    (not_not.mpr (ht.trans (hx s hs).symm))
  change y t ≠ y (ref ρ) at hu
  change y (ρ.map s) ≠ y (ref ρ) at hn
  revert hu hv hn
  cases y t <;> cases y (ρ.map s) <;> cases y (ref ρ) <;> simp

theorem good_signed (hs : Actual P A) (hp : ∀ i, source i ∘ shift A.offset ∈ A)
    (hx : x ∈ P.all) (hc : ρ.Cold x) : Good P A.signed ρ x := by
  apply Good.low hc
  rcases P.mem_all.mp hx with h|h
  · obtain ⟨i,rfl⟩ := mem_base.mp h
    exact ⟨_,hp i,A.tag_primary _,Or.inr rfl⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hw,he⟩ := hs _ h
  exact ⟨_,hw,he,Or.inr rfl⟩

theorem waste_signed (hs : Actual P A) (hp : ∀ i, source i ∘ shift A.offset ∈ A)
    (hz : z ∈ P.gates) (hx : x ∈ P.args z) (hy : y ∈ P.args z)
    (hd : Depends z x y) (hc : ρ.Cold z) (ha : ρ.Cold x) (hb : ρ.Live y) :
    waste P A.signed ρ z = 1 :=
  ite_eq_left ⟨Or.inr ⟨x,hx,good_signed hs hp (P.source hz hx) ha,controls_cold hd ha hc hb⟩,
    y,hy,fun h => hb h.cold⟩

theorem loss_le (hs : Actual P A) (hp : ∀ i, source i ∘ shift A.offset ∈ A)
    (hz : z ∈ P.gates) : loss ρ P z ≤ waste P A.signed ρ z := by
  obtain ⟨x,y,hn,he,hg⟩ := P.valid z hz
  have h₁ (hc : ρ.Cold z) (ha : ρ.Cold x) (hb : ρ.Live y) :=
    waste_signed hs hp hz (by simp [he]) (by simp [he]) hg.dep hc ha hb
  have hd : Depends z y x := fun _ _ h => (hg.dep _ _ h).symm
  have h₂ (hc : ρ.Cold z) (ha : ρ.Cold y) (hb : ρ.Live x) :=
    waste_signed hs hp hz (by simp [he]) (by simp [he]) hd hc ha hb
  rw [loss,liveSet,intersect_card P _ hz hn he,toll,he]
  by_cases hx : ρ.Live x <;> by_cases hy : ρ.Live y <;> by_cases hc : ρ.Live z <;>
    simp [hx,hy,hc]
  · rw [h₂ (by_contra hc) (by_contra hy) hx]
  rw [h₁ (by_contra hc) (by_contra hx) hy]

theorem signed_le (hs : Actual P A) (hp : ∀ i, source i ∘ shift A.offset ∈ A) (ρ : Slice n r) :
    signed P ρ ≤ positive P A.signed ρ := by
  apply Nat.add_le_add _ (sum_le_sum (fun _ h => loss_le hs hp h))
  apply sum_le_sum_of_subset
  intro x hx
  obtain ⟨hx,hc⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,good_signed hs hp hx hc⟩

theorem double_refund (h : ¬SingleSign P A ρ) :
    A.signed.fees ρ P + 1 ≤ A.tokens.card := by
  unfold SingleSign at h
  push Not at h
  obtain ⟨x,hx,hc,u,_,v,_,he,hf,hn⟩ := h
  have hs := Book.collision (he.trans hf.symm) hn
  rw [he] at hs
  apply le_trans _ (show (∑ w ∈ P.all, A.extra w) ≤ A.tokens.card from by
    unfold Book.extra
    rw [← card_filter]
    exact card_le_card fun _ hx => (mem_filter.mp hx).2)
  have hh := sum_le_sum (s:=P.all.erase x) (fun w _ => A.signed.due_le ρ w)
  change (∑ w ∈ P.all.erase x, A.signed.due ρ w) ≤ ∑ w ∈ P.all.erase x, A.extra w at hh
  rw [Book.fees,← sum_erase_add _ _ hx,← sum_erase_add _ A.extra hx,
    Book.due,ite_eq_left ⟨rfl,hc⟩,show A.extra x = 1 from ite_eq_left hs]
  omega

theorem signed_refund (ht : P.Trimmed f) (hs : Actual P A) (hf : f ∈ A)
    (hl : A.tag f = f) (hp : ∀ i, source i ∘ shift A.offset ∈ A)
    (hq : Aligned (cofactor e g hg p) A.offset b) (hr : seven p = false)
    (hm : Sections e f g) (hd : ¬SingleSign P A (cofactor e g hg p)) :
    let ρ := cofactor e g hg p
    ∃ k, ∃ Q : Program signature r k, ∃ u : Wire r,
      u ∘ shift b ∈ available interpretation Q ∧ Covers e f g p u ∧
      k ≤ Q.cost bcost + A.tokens.card ∧
      Q.cost bcost + 7 + signed P ρ ≤ P.gates.card := by
  obtain ⟨j,Q,u,hQ,hu,hb,hc⟩ := positive_refund (A:=A.signed) ht hs hf hl hp hq hr hm
  have hn := double_refund hd
  have hv := signed_le hs hp (cofactor e g hg p)
  rw [show A.signed.mixed = true by rfl,Bool.toNat_true] at hb
  exact ⟨_,Q,u,hQ,hu,by omega,by omega⟩
end QGCT.Gap.PairTests.Isolation.ExactOr
