module

public import QGCT.Quantum.PanelReverse

/-!
# The full data square programs the required three coordinates

The ordinary completion already ensures positive degrees. The reverse
orientation cannot recognize the first two requested tails. One
setting outside X works for every filling of the entire X-by-X square.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Panel

open QGCT.Quantum.Switch

variable {m : ℕ} {x y z : BitString (m*m)} {u v w : Fin m}

open QGCT.Quantum.Shield

variable {X : Finset (Fin m)} {r s : Fin 6} {t : Fin 6 → Fin m}

namespace Layout

variable (L : Layout X)

variable (ht : ∀ i, t i ∈ X)
include ht

lemma positive_all (x) : positive m (L.graph t x) = true := by
  rw [positive_iff]
  intro v
  by_cases hv : v ∈ L.H
  · obtain ⟨r,rfl⟩ := (L.poles _).mp hv
    have ne := ne_of_mem_of_not_mem (ht r) (L.outside r)
    exact ⟨⟨_,ne,(L.out_iff ht).mpr ⟨L.off (ht _),L.aux_off (ht _)⟩⟩,
      ⟨_,ne,(L.in_iff ht).mpr (Or.inl rfl)⟩⟩
  have hh : L.aux 5 = ∅ :=
    card_eq_zero.mp ((L.aux_count 5).trans (by decide))
  refine ⟨?_,⟨L.pole 5,ne_of_mem_of_not_mem (L.mem _) hv,
    (L.out_iff ht).mpr ⟨hv,by simp [hh]⟩⟩⟩
  by_cases hc : v = L.c
  · subst v
    exact ⟨_,ne_of_mem_of_not_mem (ht 0) L.c_out,(L.arc_iff _ _ _ _).mpr (Or.inr
      (Or.inr (Or.inr ⟨hv,Or.inr ⟨rfl,rfl⟩⟩)))⟩
  exact ⟨_,Ne.symm hc,(L.arc_iff _ _ _ _).mpr (Or.inr
    (Or.inr (Or.inr ⟨hv,Or.inl ⟨hc,rfl⟩⟩)))⟩

variable (hm : X.card+20 ≤ m)
include hm

lemma reverse_low (hr : r.val ≤ 3) :
    hub r v (reverse (L.graph t x)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨ha,hb⟩ := hub_iff.mp h
  rw [reverse_neighbors] at ha hb
  by_cases hv : v ∈ L.H
  · obtain ⟨s,rfl⟩ := (L.poles _).mp hv
    have he := ha.trans_eq (L.in_size ht s x)
    omega
  by_cases hc : v = L.c
  · subst v
    have := hb.trans (L.collector ht x)
    omega
  have := ha.trans (L.in_sparse hv hc)
  omega

lemma reverse_off (x) : test m (reverse (L.graph t x)) = false := by
  have hr (p q : Fin 6) (h : p.val ≤ 3) : readArc p q (reverse (L.graph t x)) = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨v,hv,_⟩ := read_iff.mp he
    obtain ⟨u,_,hu,_⟩ := label_iff.mp hv
    rw [L.reverse_low ht hm h] at hu
    contradiction
  simp [test,hr 0 1 (by decide),hr 2 3 (by decide)]

lemma reads (p q : Fin 6) (ne : t p ≠ t q) (x) :
    readArc p q (L.graph t x) = x (edge (t p) (t q)) := by
  apply Bool.eq_iff_iff.mpr
  rw [read_iff]
  constructor
  · rintro ⟨v,hv,u,_,hu,he⟩
    rw [(L.label_exact ht hm).mp hv,(L.label_exact ht hm).mp hu] at he
    rwa [graph,own _ _ (internal_iff.mpr ⟨ht _,ht _⟩)] at he
  intro he
  exact ⟨_,(L.label_exact ht hm).mpr rfl,_,ne.symm,(L.label_exact ht hm).mpr rfl,
    (own _ _ (internal_iff.mpr ⟨ht _,ht _⟩)).trans he⟩

theorem evaluates (hne : t 0 ≠ t 1) (hne' : t 2 ≠ t 3) (hne'' : t 4 ≠ t 5) (x) :
    accept m (L.graph t x) =
      ((x (edge (t 0) (t 1)) && x (edge (t 4) (t 5))) || x (edge (t 2) (t 3))) := by
  rw [accept,L.reverse_off ht hm,Bool.or_false,test,L.positive_all ht _,Bool.true_and,
    L.reads ht hm _ _ hne,L.reads ht hm _ _ hne'',L.reads ht hm _ _ hne']

end Layout

/-- Agreement with the explicit predicate on the whole family of
programmed squares. No condition is imposed on other graphs. -/
def Program (f : BooleanFunction (m*m)) : Prop :=
  ∀ (X : Finset (Fin m)) (L : Layout X) (t : Fin 6 → Fin m),
  (∀ r, t r ∈ X) → X.card+20 ≤ m → ∀ x, f (L.graph t x) = accept m (L.graph t x)

lemma basic (m : ℕ) : Program (accept m) := fun _ _ _ _ _ _ => rfl

theorem Program.selector {f : BooleanFunction (m*m)} (h : Program f) {a v g d b e : Fin m} (ha : a ∈ X) (hv : v ∈ X)
    (hg : g ∈ X) (hd : d ∈ X) (hb : b ∈ X) (he : e ∈ X)
    (hav : a ≠ v) (hgd : g ≠ d) (hbe : b ≠ e) (hm : X.card+20 ≤ m) :
    ∃ z : BitString (m*m), ∀ x, f (splice X x z) =
      ((x (edge a v) && x (edge b e)) || x (edge g d)) := by
  obtain ⟨L⟩ := layout hm
  let t : Fin 6 → Fin m := ![a,v,g,d,b,e]
  have ht (i) : t i ∈ X := by
    fin_cases i
    · exact ha
    · exact hv
    · exact hg
    · exact hd
    · exact hb
    exact he
  exact ⟨L.setting t,fun x => (h X L t ht hm x).trans (L.evaluates ht hm hav hgd hbe x)⟩

theorem selector {a v g d b e : Fin m} (ha : a ∈ X) (hv : v ∈ X)
    (hg : g ∈ X) (hd : d ∈ X) (hb : b ∈ X) (he : e ∈ X)
    (hav : a ≠ v) (hgd : g ≠ d) (hbe : b ≠ e) (hm : X.card+20 ≤ m) :
    ∃ z : BitString (m*m), ∀ x, accept m (splice X x z) =
      ((x (edge a v) && x (edge b e)) || x (edge g d)) :=
  (basic m).selector ha hv hg hd hb he hav hgd hbe hm

end QGCT.Quantum.Panel
