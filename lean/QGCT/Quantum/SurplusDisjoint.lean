module

public import QGCT.Quantum.SurplusCascade

/-!
# Distinct labels have disjoint reader sets

In the case p = q, p and h are both forced. They cannot feed
one another. If their successors coincide, that gate is forced as
well. One more step then yields the seventh saving.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {i j : Fin n} {g h k p q r s t : Fin C.size} {b c : Bool}

namespace Joint

variable (u : Joint A i j g r s h p p)
include u

lemma meet : Pair C p (.gate r) (.gate s) :=
  u.op.binary.both u.rp u.sq (fun e => u.rs (Wire.gate.inj e))

lemma cannot_feed : ¬ Feeds C p h := by
  intro e
  obtain ⟨k,ek⟩ := u.oh.next u.normal
  have hh := u.oh.binary.both e u.gh (fun e => u.gp (Wire.gate.inj e).symm)
  apply no_alias u.normal (u.a.open3 u.eg u.gh ek).binary ek (earlier e)
  intro x
  obtain ⟨v,hv⟩ := u.or'.binary.pair u.er
  obtain ⟨w,hw⟩ := u.swap.or'.binary.pair u.ds
  rw [hh.eval,u.gate.eval,u.meet.eval,hv.eval,hw.eval,u.bh,u.bp,u.br,u.swap.br]
  exact (show ∀ b x y z t,
    logic (!b) (logic b (logic (!b) x z) (logic (!b) y t)) (logic b x y) =
      logic b (logic (!b) x z) (logic (!b) y t) by decide) _ _ _ _ _

lemma covered (e : Feeds C h k) (ht : t ∈ ready A i j (!bit C g)) :
    t = g ∨ t = r ∨ t = s ∨ t = h ∨ t = p ∨ t = k := by
  obtain ⟨eg,er,es,eh⟩ := u.outward e
  have ep : k ≠ p := by
    intro he
    have e' : Feeds C h p := he ▸ e
    rw [Feeds,u.meet.args_eq] at e'
    simp [u.hr,u.swap.hr] at e'
  have hsub := insert_subset (u.fixed_h.ready (u.a.open3 u.eg u.gh e) e) u.hits
  have hh := eq_of_subset_of_card_le hsub (u.price_shared.trans (by
    rw [card_insert_of_notMem (by simp [eg,er,es,eh,ep]),u.size];simp))
  rw [← hh] at ht
  simp only [mem_insert,mem_singleton] at ht
  tauto

lemma narrow (e : Feeds C h k) : Brief.Fork C i g r h p k := by
  refine ⟨u.eg,u.er,fun _ et => u.double u.a u.eg u.er u.gr et,u.gh,u.rp,e,
    u.sole u.a u.eg u.gh,u.sole u.a u.er u.rp,?_,?_,?_,u.og.out,u.or'.out,u.oh.out,u.op.out⟩
  · intro t et
    have ht := u.covered e (u.fixed_h.ready (u.a.open3 u.eg u.gh et) et)
    obtain ⟨hg,hr,hs,hh⟩ := u.outward et
    have hp : t ≠ p := by
      intro he
      have he' : Feeds C h p := he ▸ et
      rw [Feeds,u.meet.args_eq] at he'
      simp [u.hr,u.swap.hr] at he'
    tauto
  · intro t et
    have hp := u.fixed_r.both u.fixed_s u.meet
    have ht := u.covered e (hp.ready (u.a.open3 u.er u.rp et) et)
    have hg : t ≠ g := fun h => u.no_return u.a u.er u.eg u.rp (h ▸ et)
    have hh : t ≠ h := fun h => u.cannot_feed (h ▸ et)
    have := before et
    have := before u.rp
    have := before u.sq
    omega
  intro ho
  obtain ⟨_,_,hv,_⟩ := u.normal.shift g u.og.binary.pos false
  have hne := hv.output
  rw [ho] at hne
  exact hne (hv.inputs i)

theorem impossible : False := by
  obtain ⟨k,e⟩ := u.oh.next u.normal
  have ok := u.a.open3 u.eg u.gh e
  obtain ⟨l,el⟩ := u.op.next u.normal
  have hp := u.fixed_r.both u.fixed_s u.meet
  have h₀ := before u.gh
  have h₁ := before e
  have h₂ := before u.rp
  have h₃ := before u.sq
  have h₄ := before el
  have hl : l = k := by
    have he := u.covered e (hp.ready (u.a.open3 u.er u.rp el) el)
    have hlg : l ≠ g := fun h => u.no_return u.a u.er u.eg u.rp (h ▸ el)
    have hlh : l ≠ h := fun h => u.cannot_feed (h ▸ el)
    omega
  subst l
  have hk := u.fixed_h.both hp (ok.binary.both e el (fun h => u.hp (Wire.gate.inj h)))
  obtain ⟨t,et⟩ := ok.next u.normal
  have hf : Brief.Fused C E 3 i :=
    ⟨k,(u.narrow e).close,(u.narrow e).dominates,j,u.d.mem,u.ne,(u.swap.narrow e).dominates⟩
  have := u.covered e (hk.ready (u.a.open4 hf u.eg u.gh e et) et)
  have := before et
  omega

end Joint

theorem Rigid.unique_reader (f : Rigid A) (a : Label A i) (d : Label A j)
    (eg : Reads C i g) (dg : Reads C j g) : i = j := by
  by_contra h
  obtain ⟨r,hr,er⟩ := a.other g
  obtain ⟨s,hs,ds⟩ := d.other g
  obtain ⟨t,ht⟩ := (a.open1 eg).next f.normal
  obtain ⟨p,hp⟩ := (a.open1 er).next f.normal
  obtain ⟨q,hq⟩ := (d.open1 ds).next f.normal
  have u : Joint A i j g r s t p q :=
    ⟨f,a,d,h,eg,dg,er,ds,hr,hs,ht,hp,hq⟩
  have := u.common
  subst q
  exact u.impossible

end QGCT.Quantum.Surplus
