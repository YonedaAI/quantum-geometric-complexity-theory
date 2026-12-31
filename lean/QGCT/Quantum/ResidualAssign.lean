module

public import QGCT.Quantum.ResidualBypass

/-!
# Simultaneous assignments in the presence of dead computation
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {π : BitString n → Prop}
    (D : Frame C A π)

variable {S : Finset (Fin n)}

def fixRaw (C : Circuit signature n 1) (S : Finset (Fin n)) (z : BitString n) :
    Wire n C.size → Atom (Wire n C.size)
  | .input i => if i ∈ S then .fixed (z i) else .lit (.input i) true
  | .gate g => .lit (.gate g) true

def set (h : S ⊆ D.active) (z : BitString n) : D.Update where
  remaining := D.active \ S
  sub := sdiff_subset
  kept := D.live
  smaller := le_rfl
  output := D.keep
  hard := D.binary_subset
  value i := if i ∈ S then z i else D.z i
  same := fun g _ hg => ite_eq_right (fun hi => disjoint_left.mp (D.free g) hg (h hi))
  add := Wire.elim (fun i => if i ∈ S then {i} else ∅) (fun _ => ∅)
  op := fixRaw C S z
  free := by
    intro w
    cases w with
    | gate => exact disjoint_empty_left _
    | input i => by_cases hi : i ∈ S <;> simp [hi]
  before := by
    intro g w hw q hq
    cases w with
    | gate t =>
      obtain rfl : q = t := Wire.gate.inj (mem_singleton.mp hq)
      exact D.earlier _ _ hw
    | input i => by_cases hi : i ∈ S <;> simp [fixRaw,hi,Atom.deps] at hq
  explain := by
    intro w x _ hx
    cases w with
    | gate => rfl
    | input i =>
      rw [fixRaw]
      split
      · rename_i hi
        have hh := hx i (by simp [hi])
        simp only [ite_eq_left hi] at hh
        exact hh.symm
      rfl

open Classical
def constantGates := D.live.filter fun g => ∃ b, D.form g = .pass (.fixed b)

lemma constants_separate : D.Separate D.constantGates := by
  constructor
  · intro g hg
    obtain ⟨ht,b,hb⟩ := mem_filter.mp hg
    exact mem_sdiff.mpr ⟨ht,fun h => by have := D.mem_binary.mp h;rw [hb] at this;cases this⟩
  intro g hg q _
  obtain ⟨b,hb⟩ := (mem_filter.mp hg).2
  simp [hb,Form.deps,Atom.deps]

def simplify (h : S ⊆ D.active) (z : BitString n) :=
  let Y := (D.set h z).apply
  (Y.passThrough Y.constants_separate).apply

lemma simplify_bounded (h : S ⊆ D.active) (z : BitString n) (hk : D.bounded K) :
    (D.simplify h z).bounded K := Update.bounded _ (Update.bounded _ hk)

lemma simplify_bound (h : S ⊆ D.active) (z : BitString n) (hk : D.bounded K) (hd : D.Bound P) :
    (D.simplify h z).Bound (P+K+K*(P+K)) := by
  have hs : (D.set h z).apply.Bound (P+K*1) := by
    apply Update.bound _ hk hd
    intro w
    cases w with
    | gate => simp [set]
    | input i => by_cases hi : i ∈ S <;> simp [set,hi]
  rw [mul_one] at hs
  exact bypass_bound _ _ (Update.bounded _ hk) hs

lemma simplify_binary (h : S ⊆ D.active) (z : BitString n) :
    (D.simplify h z).binary ⊆ (D.set h z).apply.binary := Update.binary _

lemma simplify_reader (h : S ⊆ D.active) (z : BitString n)
    {i : Fin n} (hi : i ∈ S) {g : Fin C.size} (hg : Wire.input i ∈ (D.form g).deps) :
    g ∉ (D.simplify h z).binary := by
  intro hb
  have hd := (D.set h z).apply.mem_binary.mp (D.simplify_binary h z hb)
  exact Form.loses_pair (f:=fixRaw C S z) hg (by rw [fixRaw,ite_eq_left hi]) hd

lemma simplify_after (h : S ⊆ D.active) (z : BitString n)
    {g q : Fin C.size} (hg : g ∈ D.live) (hq : Wire.gate g ∈ (D.form q).deps)
    {b : Bool} (he : (D.form g).subst (fixRaw C S z) = .pass (.fixed b)) :
    q ∉ (D.simplify h z).binary := by
  let Y := (D.set h z).apply
  have he' : Y.form g = .pass (.fixed b) := he
  have hmem : g ∈ Y.constantGates := mem_filter.mpr ⟨hg,b,he'⟩
  have hs : Y.skip Y.constantGates (.gate g) = .fixed b := by
    rw [skip,ite_eq_left hmem,relay,he']
  by_cases hdep : Wire.gate g ∈ (Y.form q).deps
  · exact fun hb => Form.loses_pair hdep hs ((D.simplify h z).mem_binary.mp hb)
  intro hb
  have hbin := Y.mem_binary.mp (D.simplify_binary h z hb)
  change ((D.form q).subst (fixRaw C S z)).binary = true at hbin
  change Wire.gate g ∉ ((D.form q).subst (fixRaw C S z)).deps at hdep
  cases hv : D.form q with
  | pass => rw [hv] at hbin;cases hbin
  | pair d u s v t =>
    rw [hv] at hq hbin hdep
    simp only [Form.deps,mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl
    · rw [Form.subst] at hdep hbin
      rcases ha : (fixRaw C S z v).phase t with ⟨w,r⟩ | (_|_) <;>
        rw [ha] at hdep hbin <;> simp [Form.join,Form.deps,Form.binary,fixRaw,Atom.phase] at hdep hbin
    rw [Form.subst] at hdep hbin
    rcases ha : (fixRaw C S z u).phase s with ⟨w,r⟩ | (_|_) <;>
      rw [ha] at hdep hbin <;> simp [Form.join,Form.deps,Form.binary,fixRaw,Atom.phase] at hdep hbin

end Frame

end QGCT.Quantum.Residual
