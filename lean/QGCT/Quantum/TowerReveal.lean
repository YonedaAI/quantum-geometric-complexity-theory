module

public import QGCT.Quantum.TowerPath

/-!
# A pivotal variation forces transmission of the actual gate operand
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope QGCT.Quantum.Residual.Tower

namespace QGCT.Quantum.Residual.Frame

variable {n k : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q : Fin C.size} {p : Wire n C.size}

open scoped Classical

variable {S : Finset (Fin n)} {e : ℕ} {f : Form (Wire n C.size)}

variable {r : Fin C.size}
variable {J : Finset (Fin C.size)}

variable {f' : Fin n → Fin C.size}

lemma Port.outside (a : D.Port k i g) (S : Finset (Fin n)) :
    g ∉ S.biUnion D.ahead := by
  intro h
  obtain ⟨_,_,hq⟩ := mem_biUnion.mp h
  exact (mem_sdiff.mp hq).2 a.binary_mem

lemma Routes.still (h : D.Routes k f' S) (px : π x) (py : π y) (hv : Varies x y S)
    (hx : ∀ j ∈ S, Fixed x D.z (D.pathLocks j))
    (a : D.Port k i g) (ht : ∀ j ∈ S, g < f' j) :
    sig C g x = sig C g y := by
  by_contra he
  obtain ⟨j,hj,hg,_⟩ := h.first px py hv hx (D.binary_subset a.binary_mem) (a.outside _) he
  exact (ht j hj).not_ge hg

namespace Port

variable (a : D.Port k i g)

lemma source (px : π x) (py : π y)
    (hx : Fixed x D.z (D.pathLocks i)) (hy : Fixed y D.z (D.pathLocks i)) :
    traceAt C x a.wire = traceAt C y a.wire ↔ x i = y i := by
  rcases a.route with ⟨e,_⟩|⟨q,e,hr,⟨c,hq⟩,_⟩
  · rw [e];rfl
  have hh : q ∈ D.ahead i := mem_sdiff.mpr ⟨by rw [hr];simp,fun e => by
    have := D.mem_binary.mp e
    rw [hq] at this
    contradiction⟩
  have hsub : D.context q ⊆ D.pathLocks i :=
    fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨q,hh,mem_union_right _ h⟩)
  have hl := (mem_filter.mp (mem_sdiff.mp hh).1).1
  rw [e,← D.explain _ hl _ px (fun _ h => hx _ (hsub h)),
    ← D.explain _ hl _ py (fun _ h => hy _ (hsub h)),hq]
  cases c
  · change (!x i) = (!y i) ↔ _
    simp
  rfl

lemma block (px : π x) (hc : Fixed x D.z (D.context g))
    (he : traceAt C x a.wire = a.bit) : sig C g x = a.bit := by
  rw [sig,← D.explain _ (D.binary_subset a.binary_mem) _ px hc]
  rcases a.binary with h|h
  · rw [h,merge_eval,he,merge_forces]
  rw [h,merge_eval,merge_comm,he,merge_forces]

lemma reveal (px : π x) (py : π y) (hx : Fixed x D.z (D.pathLocks i))
    (hv : Varies x y {i}) (he : sig C D.out x ≠ sig C D.out y) :
    sig C g x = traceAt C x a.wire := by
  have ho : D.out ∉ ({i} : Finset _).biUnion D.ahead := by
    intro h
    obtain ⟨j,hj,hq⟩ := mem_biUnion.mp h
    exact (a.before (mem_singleton.mp hj ▸ hq)).2.2.2.2 rfl
  have ht : D.Routes k (fun _ => g) {i} := by
    intro j hj
    rw [mem_singleton.mp hj]
    exact ⟨a⟩
  obtain ⟨_,_,_,h₁,h₂,hh⟩ := ht.first px py hv (by simpa using hx) D.keep ho he
  have hn : x i ≠ y i := by
    intro h
    have : x = y := by
      funext i'
      by_cases e : i' = i
      · rwa [e]
      exact hv _ (notMem_singleton.mpr e)
    exact he (by rw [this])
  have hy : Fixed y D.z (D.pathLocks i) := by
    intro r hr
    exact (hv r (fun e => disjoint_left.mp (D.path_free i) hr
      ((mem_singleton.mp e).symm ▸ a.active))).symm.trans (hx _ hr)
  have hw := mt (a.source px py hx hy).mp hn
  by_cases h : traceAt C x a.wire = a.bit
  · exact (a.block px h₁ h).trans h.symm
  have ht' : traceAt C y a.wire = a.bit := by
    cases e : traceAt C x a.wire <;> cases f : traceAt C y a.wire <;> cases q : a.bit <;> simp_all
  have hn' : sig C g x ≠ a.bit := fun e => hh (e.trans (a.block py h₂ ht').symm)
  cases e : sig C g x <;> cases f : traceAt C x a.wire <;> cases q : a.bit <;> simp_all

end Port

end QGCT.Quantum.Residual.Frame
