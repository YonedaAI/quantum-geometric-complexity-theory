module

public import QGCT.Quantum.PanelGraph

/-!
# Monotonicity, diagonal independence and symmetry
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Panel

open QGCT.Quantum.Switch

variable {m : ℕ} {x y z : BitString (m*m)} {u v w : Fin m}

open Equiv

def Embeds (x y : BitString (m*m)) (ρ : Perm (Fin m)) :=
  ∀ v u, u ≠ v → x (edge v u) = true → y (edge (ρ v) (ρ u)) = true

namespace Embeds

variable {ρ : Perm (Fin m)} (h : Embeds x y ρ)
include h

lemma count (b : Bool) (v : Fin m) :
    (neighbors b v x).card ≤ (neighbors b (ρ v) y).card := by
  apply card_le_card_of_injOn ρ _ ρ.injective.injOn
  intro u hu
  obtain ⟨hne,he⟩ := mem_neighbors.mp hu
  refine mem_neighbors.mpr ⟨ρ.injective.ne hne,?_⟩
  cases b
  · exact h _ _ hne he
  exact h _ _ hne.symm he

lemma mark {r : Fin 6} (hu : hub r u x = true) : hub r (ρ u) y = true := by
  obtain ⟨ha,hb⟩ := hub_iff.mp hu
  exact hub_iff.mpr ⟨ha.trans (h.count _ _),hb.trans (h.count _ _)⟩

lemma endpoint {r : Fin 6} (hv : label r v x = true) : label r (ρ v) y = true := by
  obtain ⟨u,ne,hu,he,he'⟩ := label_iff.mp hv
  exact label_iff.mpr ⟨ρ u,ρ.injective.ne ne,h.mark hu,h _ _ ne he,h _ _ ne.symm he'⟩

lemma request {p q : Fin 6} (hr : readArc p q x = true) : readArc p q y = true := by
  obtain ⟨v,hv,u,ne,hu,he⟩ := read_iff.mp hr
  exact read_iff.mpr ⟨_,h.endpoint hv,_,ρ.injective.ne ne,h.endpoint hu,h _ _ ne he⟩

lemma all_positive (hx : positive m x = true) : positive m y = true := by
  apply positive_iff.mpr
  intro w
  obtain ⟨v,rfl⟩ := ρ.surjective w
  obtain ⟨⟨u,ne,he⟩,⟨t,ne',he'⟩⟩ := positive_iff.mp hx v
  exact ⟨⟨ρ u,ρ.injective.ne ne,h _ _ ne he⟩,⟨ρ t,ρ.injective.ne ne',h _ _ ne'.symm he'⟩⟩

theorem accepts (hx : test m x = true) : test m y = true := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true] at hx ⊢
  exact ⟨h.all_positive hx.1,hx.2.imp (fun e => ⟨h.request e.1,h.request e.2⟩) h.request⟩

end Embeds

theorem monotone (m) : Monotone (test m) := by
  intro x y h
  have he : Embeds x y (Equiv.refl _) := by
    intro v u _ hu
    have hm := h (edge v u)
    rw [hu] at hm
    exact le_antisymm (by simp) hm
  cases ht : test m x with
  | true => exact (he.accepts ht).symm.le
  | false => simp

theorem diagonal (h : ∀ v u, u ≠ v → x (edge v u) = y (edge v u)) :
    test m x = test m y := by
  have a : Embeds x y (Equiv.refl _) := fun v u e he => (h v u e).symm.trans he
  have b : Embeds y x (Equiv.refl _) := fun v u e he => (h v u e).trans he
  exact Bool.eq_iff_iff.mpr ⟨a.accepts,b.accepts⟩

theorem invariant (ρ : Perm (Fin m)) (x : BitString (m*m)) :
    test m (x ∘ (Backbone.relabel ρ).symm) = test m x := by
  have a : Embeds x (x ∘ (Backbone.relabel ρ).symm) ρ := by
    intro v u _ he
    simpa [← Backbone.relabel_edge]
  have b : Embeds (x ∘ (Backbone.relabel ρ).symm) x ρ.symm := by
    intro v u _ he
    obtain ⟨v,rfl⟩ := ρ.surjective v
    obtain ⟨u,rfl⟩ := ρ.surjective u
    simpa only [Function.comp_apply,← Backbone.relabel_edge,Equiv.symm_apply_apply] using he
  exact Bool.eq_iff_iff.mpr ⟨b.accepts,a.accepts⟩

end QGCT.Quantum.Panel
