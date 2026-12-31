module

public import QGCT.Quantum.CrestBasin

/-!
# A violation forces a saturated component on three internal sites
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {g h q : Fin C.size} {Y : Finset (Fin C.size)} {e : ℕ}
    {U V L M : Finset (Fin C.size)} {W : Finset (Fin C.size)}

open scoped Classical

structure Small (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y U V : Finset (Fin C.size)) : Prop extends D.Basin k P X Y U V where
  four : U.card = 4
  three : V.card = 3
  two : D.edges V = 2
  filled : ∀ g ∈ V, (D.contacts U g).card + (D.contacts V g).card = 2

namespace Basin

variable (a : D.Basin k P X Y U V)

include a

lemma weighted : 3*U.card ≤ 4*V.card := by
  apply a.toStrong.internal a.direct a.middle
  intro g hg q hq he
  have hh : q ∈ D.exits g := mem_filter.mpr ⟨(mem_sdiff.mp hq).1,he⟩
  rcases mem_union.mp hg with h|h
  · exact a.users _ h hh
  exact a.closed _ h _ hh hq

lemma full_sum :
    ∑ g ∈ V, ((D.contacts U g).card + (D.contacts V g).card) = U.card + D.edges V := by
  rw [sum_add_distrib,← D.incidence U (a.middle.trans sdiff_subset)]
  have h (g) (hg : g ∈ U) : (D.exits g ∩ V).card = 1 := by
    obtain ⟨q,hq,he⟩ := a.next hg
    rw [inter_eq_left.mpr (a.users _ hg),he,card_singleton]
  rw [sum_congr rfl h,sum_const,smul_eq_mul,mul_one]
  rfl

lemma small (he : V.card ≤ D.edges V + 1) (h : 5*V.card < 4*U.card) :
    D.Small k P X Y U V := by
  have hs := a.full_sum
  have h₁ (g : Fin C.size) (_ : g ∈ V) := D.sum_contacts g a.disjoint
  have h₂ : ∑ _ ∈ V, 2 = 2*V.card := by simp [mul_comm]
  have h₃ := sum_le_sum h₁
  have h₄ := a.weighted
  refine ⟨a,by omega,by omega,by omega,?_⟩
  intro g hg
  refine eq_of_le_of_not_lt (h₁ g hg) ?_
  intro hn
  have h₅ := sum_lt_sum h₁ ⟨_,hg,hn⟩
  omega

theorem ratio (h : ∀ {L M}, ¬ D.Small k P X Y L M) : 4*U.card ≤ 5*V.card := by
  induction V using Finset.strongInductionOn generalizing U with
  | _ V ih =>
    rcases D.edges_or_split V with he|⟨W,hw,hn,hh⟩
    · exact le_of_not_gt fun e => h (a.small he e)
    obtain ⟨L,hL,h₁,h₂⟩ := a.split hh hw.1
    have h₃ : V \ W ⊂ V := by
      obtain ⟨g,hg⟩ := hn
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hw.1 hg))).2 hg⟩
    have h₄ := ih W hw h₁
    have h₅ := ih _ h₃ h₂
    have := card_sdiff_add_card_eq_card hw.1
    have := card_sdiff_add_card_eq_card hL
    omega

end Basin

end QGCT.Quantum.Residual.Frame
