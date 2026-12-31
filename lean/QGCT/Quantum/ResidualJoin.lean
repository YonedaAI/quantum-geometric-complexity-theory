module

public import QGCT.Quantum.ResidualNoSharing

/-!
# Forcing one arm excludes a return from a merge

When two direct readers merge, a return to the opposite reader
of the first label makes that reader a copy of the first label
once the second arm has been forced. This already supplies four
savings on one assignment, independent of the remaining fanout.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}

variable {r s t l : Fin C.size}

/-- The four readers of two labels feeding a merge. -/
structure Join (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (i j : Fin n) (g r h s q : Fin C.size) (b : Bool) : Prop
    extends D.Rules P X Y where
  left : i ∈ D.selected k X Y
  right : j ∈ D.selected k X Y
  ne : i ≠ j
  first : D.Twins i g r
  second : D.Twins j h s
  gj : g ≠ h
  gs : g ≠ s
  rh : r ≠ h
  rs : r ≠ s
  incoming : ∃ w, D.Pair g b (.input i) w
  other : ∃ w, D.Pair h b (.input j) w
  site : D.Pair q (!b) (.gate g) (.gate h)

namespace Join

variable (J : D.Join k P X Y i j g r h s q b)

include J

lemma swap : D.Join k P X Y j i h s g r q b :=
  ⟨J.toRules,J.right,J.left,J.ne.symm,J.second,J.first,J.gj.symm,J.rh.symm,J.gs.symm,
    J.rs.symm,J.other,J.incoming,J.site.swap⟩

lemma safe : D.Safe Y 4 q := (safe_reader J.left J.first.first).step J.site.left

lemma qr : q ≠ r := ne_of_mem_of_not_mem J.site.left
  (J.toRules.separate J.left J.first.first J.first.second)

omit J in
private lemma absorb (b x y : Bool) :
    operation (!b) x (operation (!b) (operation b x y) b) = x := by
  cases b <;> cases x <;> simp [operation]

/-- Forcing the other arm alone makes this return redundant. -/
lemma no_return : r ∉ D.exits q := by
  intro hr
  obtain ⟨p,hp⟩ := J.incoming
  obtain ⟨w,hw⟩ := J.other
  obtain ⟨_,hv⟩ := J.toRules.other J.left J.first hp
  obtain ⟨_,hret⟩ := J.toRules.two (safe_reader J.left J.first.second).clear.mass
    J.first.second hr (by simp)
  rw [hret.bit hv] at hret
  have hf := hw.force J.toRules (D.raw P b (mem_singleton_self j))
  have he := ((Holds.join hf (hp.value J.toRules {j} b)).join
    (J.site.value J.toRules {j} b)).join (hret.value J.toRules {j} b)
  have hs : D.Saved P {j} b r := by
    refine Saved.copy J.first.second (he.map ?_) (by decide)
    intro x hx
    obtain ⟨⟨⟨e₁,e₂⟩,e₃⟩,e₄⟩ := hx
    change sig C h x = b at e₁
    change sig C q x = operation (!b) (sig C g x) (sig C h x) at e₃
    change sig C r x = operation (!b) _ (sig C q x) at e₄
    rw [e₄,e₃,e₁,e₂,absorb]
  have hm := hs.mem (safe_reader J.left J.first.second).clear
  rw [J.toRules.receipt J.right J.second J.site.right hf] at hm
  simp [J.rh,J.rs,J.qr.symm] at hm

lemma only (h₀ : D.sealed P X Y) (hu : u ∈ D.exits q) : D.exits q = {u} := by
  obtain ⟨_,hg⟩ := J.incoming
  obtain ⟨_,hh⟩ := J.other
  have hf := hg.force J.toRules (D.raw P b (mem_insert_self i {j}))
  have hc := hh.force J.toRules (D.raw P b (show j ∈ ({i,j} : Finset _) by simp))
  have hq := J.site.constant J.toRules hf hc
  have out (w) (h : w ∈ D.exits q) :=
    J.toRules.earn (J.safe.step h).clear h hq (by decide)
  have distinct (w) (ht : w ∈ D.exits q) : w ∉ ({g,r,h,s,q} : Finset _) := by
    have hl := exit_lt ht
    simp [hl.ne',((exit_lt J.site.left).trans hl).ne',((exit_lt J.site.right).trans hl).ne',
      ne_of_mem_of_not_mem ht J.no_return,ne_of_mem_of_not_mem ht J.swap.no_return]
  have hin : {u,g,r,h,s,q} ⊆ D.paid P Y {i,j} b := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨out _ hu,(Saved.fixed hf (by decide)).mem (safe_reader J.left J.first.first).clear,
      J.toRules.direct (safe_reader J.left J.first.second).clear J.first.second (by simp) b,
      (Saved.fixed hc (by decide)).mem (safe_reader J.right J.second.first).clear,
      J.toRules.direct (safe_reader J.right J.second.second).clear J.second.second (by simp) b,
      (Saved.fixed hq (by decide)).mem J.safe.clear⟩
  have he := eq_of_subset_of_card_le hin ((h₀.six J.left J.right b).trans (by
    rw [card_insert_of_notMem (distinct _ hu)]
    simp [J.first.ne,J.second.ne,J.gj,J.gs,J.rh,J.rs,(exit_lt J.site.left).ne,
      (exit_lt J.site.right).ne,J.qr.symm,J.swap.qr.symm]))
  apply Subset.antisymm _ (singleton_subset_iff.mpr hu)
  intro w ht
  have hm := out _ ht
  rw [← he] at hm
  exact mem_singleton.mpr ((mem_insert.mp hm).resolve_right (distinct _ ht))

end Join

end Frame

end QGCT.Quantum.Residual
