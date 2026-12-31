module

public import QGCT.Gap.MaskTaps

/-!
# A cut through a shared Boolean circuit

If all input changes are confined to a set of normalized signals
and the output changes outside this set, a moving binary gate
leaves the set through an argument that changes.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Xor

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {p : Program signature n k}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

variable {x y : BitString n} {t : Tap n} {E : Finset (Wire n)}
  {o : Op} {v : Fin (signature.Arity o) → Wire n}

structure Cross (E : Finset (Wire n)) (x y : BitString n) (t : Tap n) : Prop where
  fresh : t.out ∉ E
  moves : t.out x ≠ t.out y
  via : ∃ u ∈ E, t.reads u ∧ u x ≠ u y

theorem Cross.nonzero (h : Cross E x y t) : t.out ≠ fun _ => false := by
  intro h₀
  exact h.moves (by rw [h₀])

theorem Cross.loss {ρ : BitString r → BitString n} (h : Cross E x y t)
    (ht : t ∈ taps p) (hf : ∀ u ∈ E, u x ≠ u y → Flat ρ u) : t ∈ losses ρ p := by
  obtain ⟨u,hu,hr,he⟩ := h.via
  refine mem_filter.mpr ⟨ht,h.nonzero,?_⟩
  have hu' := hf u hu he
  rcases hr with rfl|rfl
  · exact Or.inl hu'
  exact Or.inr hu'

theorem cross_gate (he : normalize (applyGate o v) ∉ E)
    (hd : normalize (applyGate o v) x ≠ normalize (applyGate o v) y) :
    bcost o = 1 ∧ Cross E x y (tap o v) ∨
    ∃ i, normalize (v i) ∉ E ∧ normalize (v i) x ≠ normalize (v i) y := by
  cases o with
  | const b => exact (hd (congrFun (static_normal ⟨b,rfl⟩) x |>.trans
      (congrFun (static_normal ⟨b,rfl⟩) y).symm)).elim
  | not =>
    have hh : normalize (applyGate Op.not v) = normalize (v 0) := by
      funext a
      change ((!v 0 a) ^^ (!v 0 (ground n))) = (v 0 a ^^ v 0 (ground n))
      simp
    rw [hh] at he hd
    exact Or.inr ⟨0,he,hd⟩
  | and | or =>
    have ht := (valid_tap (v:=v) rfl).2.1 _ _ hd
    rcases ht with hl|hr
    · by_cases h : normalize (v 0) ∈ E
      · exact Or.inl ⟨rfl,he,hd,_,h,Or.inl rfl,hl⟩
      exact Or.inr ⟨0,h,hl⟩
    by_cases h : normalize (v 1) ∈ E
    · exact Or.inl ⟨rfl,he,hd,_,h,Or.inr rfl,hr⟩
    exact Or.inr ⟨1,h,hr⟩

theorem cut (hp : f ∈ available interpretation p)
    (hi : ∀ i, x i ≠ y i → source i ∈ E) (he : normalize f ∉ E)
    (hd : normalize f x ≠ normalize f y) : ∃ t ∈ taps p, Cross E x y t := by
  induction p generalizing f with
  | empty =>
    obtain ⟨w,rfl⟩ := hp
    cases w with
    | input i =>
      change normalize (source i) ∉ E at he
      change normalize (source i) x ≠ normalize (source i) y at hd
      rw [normalized_input] at he hd
      exact (he (hi i hd)).elim
    | gate i => exact Fin.elim0 i
  | gate p l ih =>
    have hsub : taps p ⊆ taps (p.gate l) := by
      rw [taps]
      split
      · exact subset_insert _ _
      exact Finset.Subset.rfl
    rcases Set.mem_insert_iff.mp (available_step p l hp) with rfl|hp
    · rcases cross_gate he hd with ⟨hb,ha⟩|⟨i,hi,hm⟩
      · exact ⟨_,by rw [taps,ite_eq_left hb]; exact mem_insert_self _ _,ha⟩
      obtain ⟨t,ht,hc⟩ := ih ⟨l.wires i,rfl⟩ hi hm
      exact ⟨t,hsub ht,hc⟩
    obtain ⟨t,ht,hc⟩ := ih hp he hd
    exact ⟨t,hsub ht,hc⟩

end QGCT.Gap.PairTests.Isolation.Xor
