module

public import QGCT.Quantum.PinCutLink
public import QGCT.Quantum.ShieldDominator

/-!
# Colliding gates after private pinning are confined to a single vertex neighborhood

For two labels routed to the same receiving gate, one bit conveys all their joint influence on a suitably pinned subcube. A later private route still permits a third independent test there. The earliest collision therefore bounds the whole exceptional set.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.PinCut

open QGCT.Quantum.Escape (sig)
open QGCT.BooleanSemantics QGCT.Quantum.Scope

variable {m : ℕ} {C : Circuit signature (m*m) 1} {X : Finset (Fin (m*m))}
  {i j l : Fin (m*m)} {g : Fin C.size}


/-- Each label has one control. Assignments to the controls agree
when two labels use the same control. Distinct private readers are
required, while their receiving gates may coincide. -/
structure Family (C : Circuit signature (m*m) 1) (X : Finset (Fin (m*m))) where
  labels : X ⊆ arcInputs m
  pin : ↥X → Fin (m*m)
  fresh : ∀ i, pin i ∉ X
  z : BitString (m*m)
  reader : ↥X → Fin C.size
  toGate : ↥X → Fin C.size
  route : ∀ i, Link C i.val (pin i) (z (pin i)) (reader i) (toGate i)
  inj : Function.Injective reader
  output : ∃ g, C.outputs 0 = .gate g

lemma inside_near (h : i ∈ X) : i ∈ Scope.near X :=
  mem_image.mpr ⟨finProdFinEquiv.symm i,mem_union_left _ (mem_product.mpr
    ⟨mem_union_left _ (mem_image_of_mem _ h),mem_univ _⟩),finProdFinEquiv.apply_symm_apply _⟩

namespace Family

variable (D : Family C X) {a b d : ↥X}
  (hm : 42 ≤ m) (hc : C.Computes interpretation (single (directedHamiltonian m)))

def collisions := univ.filter fun a => ∃ b, a ≠ b ∧ D.toGate a = D.toGate b

include hm hc

/-- Any third receiver at or after a collision must be one of the
nearby graph entries. At most three controls are ever prescribed. -/
theorem near (ne : a ≠ b) (eq : D.toGate a = D.toGate b)
    (ht : D.toGate a ≤ D.toGate d) : d.val ∈ Scope.near {a.val,b.val} := by
  by_contra hn
  have hp := Shield.restricted (m:=m) (k:=1) ∅ (fun _ => false)
    (by simpa [Scope.vertices] using hm)
  have he : Shield.problem (m:=m) ∅ (fun _ => false) = directedHamiltonian m := by
    funext x
    rw [Shield.problem,show mix ∅ (fun _ => false) x = x by funext; simp [mix]]
  rw [he] at hp
  have hp' : Shield.Panels (directedHamiltonian m) (arcInputs m) 1 := by
    simpa [Shield.free] using hp
  let R : Finset (Fin (m*m)) := {D.pin a,D.pin b,D.pin d}
  have hr (s : ↥X) : s.val ∉ R := by
    have e (r) := ne_of_mem_of_not_mem s.property (D.fresh r)
    simp [R,e]
  have hu : R.card ≤ 3 := by
    have := card_insert_le (D.pin a) {D.pin b,D.pin d}
    have := card_insert_le (D.pin b) {D.pin d}
    have := card_singleton (D.pin d)
    unfold R
    omega
  have t := hp'.rows a.val (D.labels a.property) b.val (D.labels b.property)
    d.val (D.labels d.property) (fun e => ne (Subtype.ext e)) hn R (hr a) (hr b) (hr d) hu D.z
  have ea := D.route a
  have eb := D.route b
  rw [← eq] at eb
  refine t.no_compression (hr a) (hr b) (hr d)
    (fun x => sig C (D.toGate a) (mix R D.z x)) ?_ ?_
  · intro x y hxy
    have nd : a ≠ d := by
      rintro rfl
      exact hn (inside_near (by simp))
    have nb : b ≠ d := by
      rintro rfl
      exact hn (inside_near (by simp))
    apply ea.passes eb (D.inj.ne ne) (D.route d) (D.inj.ne nd) (D.inj.ne nb) ht
    · simp [mix,R]
    · simp [mix,R]
    intro s ns
    simp [mix,hxy s ns]
  intro x y hxy hx hsig
  have hy (p) (e : p ∈ R) : y p = D.z p := by
    have n (s : ↥X) := ne_of_mem_of_not_mem e (hr s)
    exact (hxy _ (n a) (n b)).symm.trans (hx _ e)
  have rx : mix R D.z x = x := by funext p;unfold mix;split <;> grind
  have ry : mix R D.z y = y := by funext p;unfold mix;split <;> grind
  rw [rx,ry] at hsig
  obtain ⟨o,ho⟩ := D.output
  have eo := ea.after_gate eb (hx _ (by simp [R])) (hy _ (by simp [R]))
    (hx _ (by simp [R])) (hy _ (by simp [R])) hxy hsig o
    (fun e => ea.not_out (ho.trans (congrArg _ e)))
    (fun e => eb.not_out (ho.trans (congrArg _ e)))
  have out : C.eval interpretation x 0 = C.eval interpretation y 0 := by
    change traceAt C x (C.outputs 0) = traceAt C y (C.outputs 0)
    rw [ho]
    exact eo
  rwa [hc,hc,single_apply,single_apply] at out

theorem count : D.collisions.card ≤ 8*m := by
  by_cases h : D.collisions.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨a,ha,hmin⟩ := exists_min_image _ D.toGate h
  obtain ⟨b,ne,eq⟩ := (mem_filter.mp ha).2
  exact (card_le_card_of_injOn Subtype.val (fun d hd => D.near hm hc ne eq (hmin d hd))
    (fun _ _ _ _ e => Subtype.ext e)).trans (Shield.near_pair a.val b.val)

end Family

end QGCT.Quantum.PinCut
