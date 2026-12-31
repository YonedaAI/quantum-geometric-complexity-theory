module

public import QGCT.Quantum.TowerSend
public import QGCT.Quantum.SpireMuted

/-!
# A transmitting gate fixes its other operand
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x y z : BitString n} {g h q : Fin C.size}
    {S : Finset (Fin n)} {e : ℕ} {t : Fin C.size}

open scoped Classical

variable {μ : Fin n → Fin C.size}

namespace Port

variable (a : D.Port k i g)

include a

lemma same_partner (hne : a.partner ≠ a.wire)
    (px : π x) (py : π y) (hv : Varies x y {i}) (hx : Fixed x D.z (D.pathLocks i)) :
    traceAt C x a.partner = traceAt C y a.partner := by
  have hp := a.binary.right
  cases h : a.partner with
  | input j =>
    rw [h] at hp hne
    have hj : j ≠ i := by
      rintro rfl
      rcases a.route with ⟨he,_⟩|⟨q,he,hq,_⟩
      · exact hne he.symm
      rw [hq,mem_singleton] at hp
      have he' := (mem_filter.mp a.binary.left).2
      rw [he,← hp] at he'
      exact (D.prior _ _ he').2.false
    exact hv _ (notMem_singleton.mpr hj)
  | gate q =>
    rw [h] at hp hne
    have hn : q ∉ ({i} : Finset _).biUnion D.ahead := by
      intro he
      obtain ⟨j,hj,hh⟩ := mem_biUnion.mp he
      rw [mem_singleton.mp hj] at hh
      exact hne (a.before hh).1.symm
    have hr : D.Routes k (fun _ => g) {i} := by
      intro t ht
      rw [mem_singleton.mp ht]
      exact ⟨a⟩
    by_contra he
    obtain ⟨_,_,hv,_⟩ := hr.first px py hv (by simpa using hx)
      (D.prior _ _ (feeds hp)).1 hn he
    exact hv.not_gt (exit_lt hp)

lemma late_partner (hl : D.Routes k μ S) (ht : ∀ j ∈ S, g < μ j)
    (px : π x) (py : π y) (hv : Varies x y S) (hx : ∀ j ∈ S, Fixed x D.z (D.pathLocks j)) :
    traceAt C x a.partner = traceAt C y a.partner := by
  have hp := a.binary.right
  cases h : a.partner with
  | input j =>
    rw [h] at hp
    exact hv _ (fun hh => (ht _ hh).ne ((hl _ hh).some.direct hp
      (fun e => (mem_sdiff.mp e).2 a.binary_mem)))
  | gate q =>
    rw [h] at hp
    have hn : q ∉ S.biUnion D.ahead := by
      intro he
      obtain ⟨j,hj,hh⟩ := mem_biUnion.mp he
      have he : g ∈ D.exits q := hp
      rw [((hl j hj).some.before hh).2.2.1] at he
      exact (ht j hj).ne (mem_singleton.mp he)
    by_contra he
    obtain ⟨j,hj,hv,_⟩ := hl.first px py hv hx (D.prior _ _ (feeds hp)).1 hn he
    exact (ht j hj).not_ge (hv.trans (exit_lt hp).le)

lemma partner_neutral (hne : a.partner ≠ a.wire)
    (px : π x) (py : π y) (hx : Fixed x D.z (D.pathLocks i))
    (hv : Varies x y {i}) (he : sig C D.out x ≠ sig C D.out y) :
    traceAt C x a.partner = !a.bit := by
  have ho : D.out ∉ ({i} : Finset _).biUnion D.ahead := by
    intro h
    obtain ⟨j,hj,hq⟩ := mem_biUnion.mp h
    exact (a.before (mem_singleton.mp hj ▸ hq)).2.2.2.2 rfl
  have ht : D.Routes k (fun _ => g) {i} := by
    intro j hj
    rw [mem_singleton.mp hj]
    exact ⟨a⟩
  obtain ⟨_,_,_,h₁,h₂,hh⟩ := ht.first px py hv (by simpa using hx) D.keep ho he
  have h₃ := a.same_partner hne px py hv hx
  have hn : traceAt C x a.partner ≠ a.bit := by
    intro h
    apply hh
    rw [a.binary.swap.equation px h₁,a.binary.swap.equation py h₂,← h₃,h,
      merge_forces,merge_forces]
  exact Bool.eq_not_of_ne hn

end Port

end QGCT.Quantum.Residual.Frame
