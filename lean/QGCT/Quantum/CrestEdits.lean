module

public import QGCT.Quantum.CrestDispatch

/-!
# The comparator implements a positive relay
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {x : BitString n} {g h q u v : Fin C.size} {p w : Wire n C.size}
    {b : Bool} {Y H : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ}
    {f : Form (Wire n C.size)} {U V : Finset (Fin C.size)} {β : Fin n}

open scoped Classical

variable {F : Finset (Fin C.size)}

/-- A fixed reader and a positive relay on the same retained label.
The other site of the pair need not have the same predecessor. -/
structure RelayPair (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (b : Bool)
    (β : Fin n) (g h u : Fin C.size) : Prop extends D.Rules (8*P) X Y where
  targets : T ⊆ D.doubles k X Y
  size : 4 ≤ T.card ∧ T.card ≤ 6
  hβ : β ∈ D.selected k X Y
  readers : D.Twins β g h
  fresh : β ∉ T
  forced : D.FixedAt (8*P) T b 3 (.gate g) b
  neutral : ∃ p, D.Pair h (!b) (.input β) p ∧ D.FixedAt (8*P) T b 2 p b
  after : u ∈ D.exits h

namespace RelayPair

variable (a : D.RelayPair k P X Y T b β g h u)

include a

lemma edits (hp : H ⊆ D.paid (8*P) Y T b) (hg : g ∈ H) (hh : h ∈ H) :
    ∃ G : Fin C.size → Form (Wire n C.size),
      G g = .pass (.fixed b) ∧
      G h = .pass (.lit (.input β) true) ∧
      ∀ w ∈ H, (G w).deps ⊆ (D.form w).deps ∧
        ∃ R Q, D.EditAt 6 (8*P) T H ∅ H (fun _ => b) w R Q (G w) := by
  have build (p) (hp' : p ∈ H) :
      ∃ f : Form (Wire n C.size), Light f ∧ f.deps ⊆ (D.form p).deps ∧
        D.Holds (8*P) T b 12 (fun x => f.eval (traceAt C x) = sig C p x) ∧
        (p = g → f = .pass (.fixed b)) ∧
        (p = h → f = .pass (.lit (.input β) true)) := by
    by_cases hn : p = g
    · subst p
      exact ⟨_,Light.fixed b,empty_subset _,(Holds.weaken a.forced (by decide)).map
        (fun _ e => e.symm),fun _ => rfl,fun e => (a.readers.ne e).elim⟩
    by_cases he : p = h
    · subst p
      obtain ⟨p,hs,hv⟩ := a.neutral
      refine ⟨_,Light.relay (.input β),singleton_subset_iff.mpr (mem_filter.mp hs.left).2,
        ?_,fun e => (hn e).elim,fun _ => rfl⟩
      have hu := (hs.swap.value a.toRules T b).join hv
      apply (hu.weaken (by decide)).map
      intro x hx
      obtain ⟨he,hx⟩ := hx
      change traceAt C x (.input β) = sig C h x
      rw [he,hx]
      cases b <;> simp [operation]
    obtain ⟨f,hf,hd,hv⟩ := (mem_filter.mp (hp hp')).2.2
    exact ⟨_,hf,hd,hv,fun e => (hn e).elim,fun e => (he e).elim⟩
  let _ : Nonempty (Form (Wire n C.size)) := ⟨.pass (.fixed b)⟩
  choose! G hl hd hv hf hk using build
  refine ⟨G,hf _ hg rfl,hk _ hh rfl,?_⟩
  intro p hp
  obtain ⟨R,hR,hr,he⟩ := hv p hp
  exact ⟨hd _ hp,R,T,hR,hr,le_rfl,a.size.2,(hl _ hp).ordinary,fun _ => hl _ hp,
    fun q h => ⟨(D.prior _ _ (hd _ hp h)).1,(D.prior _ _ (hd _ hp h)).2,
      notMem_empty _,p,hp,hd _ hp h⟩,he⟩

end RelayPair

namespace Quad.Comparator

variable (a : Comparator D k P X Y T b U V F β g h q u)

include a

lemma relay_pair : D.RelayPair k P X Y T b β g h u := by
  obtain ⟨v,hv,hs⟩ := a.other_color
  exact ⟨a.grade,a.targets,by rw [a.four];decide,a.hβ,a.readers,a.fresh,
    Holds.weaken a.forced (by decide),
    ⟨_,hs,Holds.weaken ((a.fixed _ hv).reduce (by decide)) (by decide)⟩,a.after⟩

lemma edits (hp : H ⊆ D.paid (8*P) Y T b) (hm : coreSet D T V F q ⊆ H) :
    ∃ G : Fin C.size → Form (Wire n C.size),
      G g = .pass (.fixed b) ∧
      G h = .pass (.lit (.input β) true) ∧
      ∀ w ∈ H, (G w).deps ⊆ (D.form w).deps ∧
        ∃ R Q, D.EditAt 6 (8*P) T H ∅ H (fun _ => b) w R Q (G w) := by
  have hf : F ⊆ H := fun _ h => hm (mem_insert_of_mem
    (mem_union_left _ (mem_union_right _ h)))
  exact a.relay_pair.edits hp (hf a.first) (hf a.second)

end Quad.Comparator

end QGCT.Quantum.Residual.Frame
