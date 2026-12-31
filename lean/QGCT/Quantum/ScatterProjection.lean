module

public import QGCT.Quantum.ScatterScan

/-!
# Preserving every local test in the augmented predicate

Only the fifth pole has outgoing degree at least m−6 and only the
collector can reach the same incoming threshold. This disables all
extra tests on every programmed graph.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv

namespace QGCT.Quantum.Scatter

open QGCT.Quantum.Switch QGCT.Quantum.Shield

variable {m : ℕ} {D T : Finset (Fin (m*m))} {u v : Fin m} {i j : Fin 20}

open QGCT.Quantum.Panel

variable {x y : BitString (m*m)} {k l : Fin 16}

namespace Blocks

variable (B : Blocks m)

lemma scan_mono (e : Embeds x y (Equiv.refl _)) (hx : B.scan x = true) :
    B.scan y = true := by
  have ht (v : Fin m) (h : reaches false (some 5) v x = true) :
      reaches false (some 5) v y = true :=
    decide_eq_true (le_trans (of_decide_eq_true h) (e.count false v))
  obtain ⟨i,k,ha,hb,hs⟩ := B.scan_iff.mp hx
  have he (a : B.Point i) : x a.val = true → y a.val = true := by
    obtain ⟨⟨v,u⟩,hne,h⟩ := mem_image.mp (mem_inter.mp a.property).1
    rw [← h]
    exact e v u (mem_activeArcs.mp hne).1.symm
  obtain ⟨a,h₁,h₂⟩ := B.sample_iff.mp hs
  exact B.scan_iff.mpr ⟨i,k,ht _ ha,ht _ hb,B.sample_iff.mpr ⟨a,he a h₁,he _ h₂⟩⟩

lemma accepts (e : Embeds x y (Equiv.refl _)) (hx : B.predicate x = true) :
    B.predicate y = true := by
  have er : Embeds (reverse x) (reverse y) (Equiv.refl _) := by
    intro v u he
    rw [reverse_edge,reverse_edge]
    exact e u v he.symm
  simp only [predicate,accept,Bool.or_eq_true,Bool.and_eq_true] at hx ⊢
  exact hx.imp (Or.imp e.accepts er.accepts) fun h =>
    ⟨e.all_positive h.1,h.2.imp (B.scan_mono e) (B.scan_mono er)⟩

lemma monotone : Monotone B.predicate := by
  intro x y h
  have he : Embeds x y (Equiv.refl _) := by
    intro v u _ hu
    have hm := h (edge v u)
    rw [hu] at hm
    exact le_antisymm (by simp) hm
  cases ht : B.predicate x with
  | true => exact (B.accepts he ht).symm.le
  | false => simp

lemma diagonal (h : ∀ v u, u ≠ v → x (edge v u) = y (edge v u)) :
    B.predicate x = B.predicate y := by
  have a : Embeds x y (Equiv.refl _) := fun v u e he => (h v u e).symm.trans he
  have b : Embeds y x (Equiv.refl _) := fun v u e he => (h v u e).trans he
  exact Bool.eq_iff_iff.mpr ⟨B.accepts a,B.accepts b⟩

lemma reversed (x : BitString (m*m)) : B.predicate (reverse x) = B.predicate x := by
  have hp : positive m (reverse x) = positive m x := by
    apply Bool.eq_iff_iff.mpr
    simp only [positive_iff,reverse_edge]
    exact forall_congr' fun _ => and_comm
  rw [predicate,predicate,accept_reverse,hp,reverse_reverse,Bool.or_comm (B.scan (reverse x))]

lemma degree (hx : B.predicate x = true) : positive m x = true := by
  rcases Bool.or_eq_true_iff.mp hx with h|h
  · exact accept_positive h
  exact (Bool.and_eq_true_iff.mp h).1

theorem program : Program B.predicate := by
  intro X L t ht hm x
  have hm' : 11 ≤ m := by omega
  have unique (a) (ha : reaches false (some 5) a (L.graph t x) = true) : a = L.pole 5 := by
    have hh := (high hm').mp ha
    by_cases hp : a ∈ L.H
    · obtain ⟨r,rfl⟩ := (L.poles _).mp hp
      rw [L.out_size ht] at hh
      exact congrArg L.pole (show r = 5 by omega)
    have := L.sparse (x:=x) ht hp
    omega
  have single (a) (ha : reaches false (some 5) a (reverse (L.graph t x)) = true) :
      a = L.c := by
    have hh := (high hm').mp ha
    rw [reverse_neighbors,Bool.not_false] at hh
    by_cases hp : a ∈ L.H
    · obtain ⟨r,rfl⟩ := (L.poles _).mp hp
      rw [L.in_size ht] at hh
      omega
    by_contra he
    have := L.in_sparse (t:=t) (x:=x) hp he
    omega
  have ha : B.scan (L.graph t x) = false := B.low fun _ _ h h' =>
    (unique _ h).trans (unique _ h').symm
  have hb : B.scan (reverse (L.graph t x)) = false := B.low fun _ _ h h' =>
    (single _ h).trans (single _ h').symm
  simp [predicate,ha,hb]

theorem projections : Projections B.predicate where
  monotone := B.monotone
  reverse := B.reversed
  ignore := fun _ _ => B.diagonal
  positive := fun _ => B.degree
  project := fun _ _ _ _ => B.program.project
  protectedRows := fun _ _ _ => B.program.restricted _ _

end Blocks

end QGCT.Quantum.Scatter
