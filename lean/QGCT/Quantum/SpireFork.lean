module

public import QGCT.Quantum.BranchReverse

/-!
# The three-reader configuration at an internal bottleneck
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x y : BitString n} {g h q u v : Fin C.size}
    {p w : Wire n C.size} {b c : Bool} {Y : Finset (Fin C.size)} {e : ℕ} {r s t l : Fin C.size}
    {α β : Fin n}

open scoped Classical

/-- Two direct readers feed q. Its latest nondirect successor u
combines q with one more direct reader and returns exclusively
to direct readers. -/
structure Fork (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n)) (Y : Finset (Fin C.size))
    (i j α : Fin n) (g r h s t l q u : Fin C.size) (b c : Bool) : Prop
    extends D.Regular k P X Y where
  bottom : D.Join k P X Y i j g r h s q b
  upper : α ∈ D.selected k X Y
  third : D.Twins α t l
  entry : ∃ w, D.Pair t c (.input α) w
  apex : D.Pair u (!c) (.gate t) (.gate q)
  private_rest : ∀ w ∈ D.exits q, w ∈ D.rest k X Y → w ≤ u
  last : D.exits u ⊆ D.frontline k X Y

namespace Fork

variable (a : D.Fork k P X Y i j α g r h s t l q u b c)

include a

lemma swap : D.Fork k P X Y j i α h s g r t l q u b c :=
  ⟨a.toRegular,a.bottom.swap,a.upper,a.third,a.entry,a.apex,a.private_rest,a.last⟩

lemma upper_front : t ∈ D.frontline k X Y := front_of_twins a.upper a.third

lemma top_rest : u ∈ D.rest k X Y := a.toRules.external a.upper_front a.apex.left

lemma safe : D.Safe Y 4 u := (safe_reader a.upper a.third.first).step a.apex.left

lemma exits : 2 ≤ (D.exits u).card := by
  obtain ⟨v,hv⟩ := a.exit a.safe.clear
  obtain ⟨β,hβ,p,hp⟩ := front (a.last hv)
  by_contra! hn
  exact a.toRules.private_source hβ hp (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr hv) (by simp;omega)).symm

lemma internal (hv : v ∈ D.exits q) (ne : u < v) : v ∈ D.frontline k X Y := by
  by_contra he
  exact ne.not_ge (a.private_rest _ hv (mem_sdiff.mpr ⟨live_exit hv,he⟩))

lemma disjoint : Disjoint (D.exits q) (D.exits u) := by
  apply disjoint_right.mpr
  intro e he hm
  obtain ⟨β,hβ,p,hp⟩ := front (a.last he)
  obtain ⟨_,ht⟩ := a.two (safe_reader hβ hp.first).clear.mass hp.first he (by simp)
  have h := feeds hm
  rw [ht.deps] at h
  simp [(exit_lt a.apex.right).ne] at h

omit a in
private lemma redundant (b x y : Bool) :
    operation (!b) (operation b x y) x = x := by
  cases b <;> cases x <;> simp [operation]

lemma no_chain : t ∉ D.exits q := by
  intro ht
  obtain ⟨_,he⟩ := a.entry
  obtain ⟨_,h⟩ := a.two (safe_reader a.upper a.third.first).clear.mass ht a.third.first (by simp)
  rw [h.bit he] at h
  apply a.toRules.no_alias (b:=false) a.safe.clear
  refine Saved.copy a.apex.right (((h.value a.toRules ∅ false).join
    (a.apex.value a.toRules ∅ false)).map ?_) (by decide)
  intro x hx
  obtain ⟨h₁,h₂⟩ := hx
  change sig C u x = operation (!c) (sig C t x) (sig C q x) at h₂
  exact h₂.trans (by rw [h₁,redundant])

end Fork

end QGCT.Quantum.Residual.Frame
