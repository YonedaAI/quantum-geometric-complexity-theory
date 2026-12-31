module

public import QGCT.Gap.PairRigidRows

/-!
# Saturation is impossible

The sibling of the first selector cannot lie on any
primary's corridor. Outside every corridor, the same
sibling would depend only on two repeated data inputs.
Either of its values can then occur while the selector
is essential, contradicting the controlling-value law.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {I : Type} {e : I × Vertex ≃ Fin n} {D : BitString n → Prop}
  {P : Scheme D} {x y z : Wire n} {i j : Fin n}

theorem Blind.pass (hb : Blind e x) (hi : Select e i)
    (ht : P.Trimmed (readout e)) (hz : P.Unique (source i) z)
    {β : Bool} (hk : ∀ s t, x s = β → x t = β → z s = z t)
    {s : BitString n} (hs : readout e s ≠ readout e (raise s i)) :
    x s ≠ β := by
  intro h
  have he := hb i hi s _ (raise_only s i)
  have hc := (Net.Corridor.beginAt P (mem_base.mpr ⟨i,rfl⟩)).step hz
  exact hc.root ht (changes (raise_only s i)) hs (hk _ _ h (he.symm.trans h))

theorem Blind.outside (hb : Blind e x) (hi : Select e i)
    (ht : P.Trimmed (readout e)) (hz : P.Unique (source i) z)
    (hx : x ∈ P.args z) : x ∈ P.exterior := by
  have hn : ¬ P.Reached x := by
    rintro ⟨w,hw,⟨hc⟩⟩
    obtain ⟨j,rfl⟩ := mem_base.mp hw
    have hj : ¬ Select e j := by
      intro he
      obtain ⟨s,t,hs,hd⟩ := (combined_reads e.toEmbedding).all e.surjective j
      exact hc.root ht (changes hd) hs (hb _ he _ _ hd)
    obtain ⟨s,t,l,hl,hd,hs,hu,hm⟩ := distinguish hi hj
    obtain ⟨β,hk⟩ := stops hz.gate hx
    have ha := hb.pass hi ht hz hk hs
    have he := hb.pass hi ht hz hk hu
    have hh : x s = x t := by revert ha he; cases x s <;> cases x t <;> cases β <;> simp
    have hw (a) (h : raise s l a ≠ raise t l a) : a = j :=
      hd a (fun he => h (by simp [raise,he]))
    exact hc.root ht (changes hw) hm
      ((hb l hl s _ (raise_only _ _)).symm.trans (hh.trans (hb l hl t _ (raise_only _ _))))
  exact Net.mem_exterior.mpr ⟨(P.mem_all.mp (P.source hz.gate hx)).resolve_left
    (fun hi => hn (P.reached_primary hi)),hn⟩

variable [Fintype I]

theorem standby_fixed (ht : Tight P e) (hx : x ∈ P.exterior)
    (s : BitString n) : x (standby e s) = x s := by
  apply same (Net.mem_exterior.mp hx).1
  intro w hw
  obtain ⟨hu,hf⟩ := ht.exterior_input hx hw
  obtain ⟨j,rfl⟩ := mem_base.mp (ht.guarded.subset hu)
  exact standby_preserves hu (fun hj => hj.privateInput ht hf) s

theorem not_tight [Nonempty I] (e : I × Vertex ≃ Fin n) (P : Scheme D) : ¬ Tight P e := by
  intro ht
  obtain ⟨i,z,x,hi,hz,hx,hb⟩ := first ht
  have he := hb.outside hi ht.used.toTrimmed hz hx
  obtain ⟨β,hk⟩ := stops hz.gate hx
  obtain ⟨s,hs⟩ := exterior_flexible ht robust_stable he β
  have hd : readout e (standby e s) ≠ readout e (raise (standby e s) i) := by
    rw [standby_dark,standby_lit hi]
    decide
  exact hb.pass hi ht.used.toTrimmed hz hk hd ((standby_fixed ht he s).trans hs)

theorem strict_network [Nonempty I] (e : I × Vertex ≃ Fin n)
    (ht : P.Used (readout e)) : n + 3 * Fintype.card I ≤ P.gates.card := by
  have hr := combined_reads e.toEmbedding
  have hp : P.Protected (robustSet e) :=
    protected_inputs (H:=core e) ht.toTrimmed
      (fun _ hi => robust_stable _ (mem_image.mpr ⟨_,hi,rfl⟩))
  by_contra! hh
  apply not_tight e P
  refine ⟨hp,ht,hr.nonbase e.surjective,?_⟩
  rw [base_card,robust_card]
  omega

end QGCT.Gap.PairTests
