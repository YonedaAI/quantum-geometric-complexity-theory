module

public import QGCT.Quantum.ScopeReach

/-!
# Every mask is retained

If a mask gate were discarded, prescribe the controlling values of
all later masks in its small reachable set. Any change must exit that
set at one of those masks, contradicting resilience.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components

namespace QGCT.Quantum.Scope.Masking.Anchors

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {M : Masking C A} (Z : M.Anchors k) {f : BooleanFunction n}

def retained := M.keep Z.Z

def discarded := Z.retainedᶜ

def ordinary := Z.retained \ M.read.marked

lemma out_retained : M.out ∈ Z.retained := M.keep_seed Z.output

lemma retained_earlier {g : Fin C.size} {p : C.Slot} (hp : p.1 ∈ Z.ordinary)
    (hs : C.slotWire p = .gate g) : g ∈ Z.retained :=
  M.keep_earlier (mem_sdiff.mp hp).1 (.single ⟨(mem_sdiff.mp hp).2,p,rfl,hs⟩)

theorem retain_mask (hc : C.Computes interpretation (single f))
    (hf : Resilient f A (k*k)) : M.read.marked ⊆ Z.retained := by
  classical
  intro g hg
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  by_contra hn
  let R := M.watches (M.reach (M.read.marker i))
  have hr : R.card ≤ k*k := (M.watches_card _).trans (Z.sparse _ hn).le
  have hi : i.val ∉ R := M.self_unwatched i
  obtain ⟨x,y,hx,hxy,he⟩ := hf _ (M.sub i.property) R hi hr M.read.setting
  let U : Set (Wire n C.size) := {w | w = .input i.val ∨
    ∃ t, M.path (M.read.marker i) t ∧ w = .gate t}
  have hU (j) (hj : x j ≠ y j) : Wire.input j ∈ U := Or.inl
    (congrArg Wire.input (by_contra (fun h => hj (hxy _ h))))
  have hO : C.outputs 0 ∉ U := by
    rw [M.output]
    rintro (h | ⟨t,ht,he⟩)
    · cases h
    cases he
    exact hn (M.keep_earlier Z.out_retained ht)
  have hne : traceAt C x (C.outputs 0) ≠ traceAt C y (C.outputs 0) := by
    change C.eval interpretation x 0 ≠ C.eval interpretation y 0
    rw [hc,hc,single_apply,single_apply]
    exact he
  obtain ⟨p,hp,hp',_,hchange⟩ := escape C U hU _ hO hne
  rcases hp with hp | ⟨t,ht,hs⟩
  · exact hp' (Or.inr ⟨M.read.marker i,.refl,congrArg Wire.gate (M.read.sole i p hp)⟩)
  have hmark : p.1 ∈ M.read.marked := by
    by_contra h
    exact hp' (Or.inr ⟨p.1,ht.tail ⟨h,p,rfl,hs⟩,rfl⟩)
  obtain ⟨j,_,hj⟩ := mem_image.mp hmark
  have hjR : j.val ∈ R := M.watch (p:=p) (mem_filter.mpr ⟨mem_univ _,t,ht,hs⟩) hj.symm
  have hy := (hxy j.val (ne_of_mem_of_not_mem hjR hi)).symm.trans (hx _ hjR)
  rw [← hj] at hchange
  exact hchange (M.read.masked j x y (hx _ hjR) hy)

end QGCT.Quantum.Scope.Masking.Anchors
