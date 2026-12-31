module

public import QGCT.Quantum.RidgeColors

/-!
# Three returns using two sites must fold into a single forced gate
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {p : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ} {f : Form (Wire n C.size)}
    {U V L : Finset (Fin C.size)} {r t : Fin C.size}

open scoped Classical

variable {F : Finset (Fin C.size)}

structure Fold (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (b : Bool)
    (U V F : Finset (Fin C.size)) (g h t q v : Fin C.size) : Prop
    extends D.Pent k P X Y T b U V F where
  same : Basin.homogeneous D V b
  returns_at : F ∩ D.marks T = {g,h,t}
  gh : g ≠ h
  tg : t ≠ g
  th : t ≠ h
  first : D.Pair q b (.gate g) (.gate h)
  second : D.Pair v b (.gate t) (.gate q)
  only : Quad.extra D P Y T b V F = {q,v}

namespace Pent

variable (a : D.Pent k P X Y T b U V F)

include a

lemma return_bit (hg : g ∈ F ∩ D.marks T) (hp : D.Pair q c (.gate g) p) : c = b := by
  obtain ⟨i,hi,r,hr⟩ := front (a.fresh (mem_inter.mp hg).1)
  obtain ⟨_,_,h⟩ := a.pair hi hr
  obtain ⟨_,_,he⟩ := a.returned hg
  obtain ⟨_,hh⟩ := a.successor hi hr h hp.left
  rw [h.bit he,Bool.not_not] at hh
  exact hp.bit hh

lemma collide (hc : (F ∩ D.marks T).card = 3)
    (hd : (Quad.extra D P Y T b V F).card ≤ 2) :
    ∃ g ∈ F ∩ D.marks T, ∃ h ∈ F ∩ D.marks T, g ≠ h ∧
      ∃ q, D.Pair q b (.gate g) (.gate h) := by
  let R := F ∩ D.marks T
  let L := Quad.extra D P Y T b V F
  let _ : Nonempty (Fin C.size) := ⟨D.out⟩
  choose! f hf using (fun g (hg : g ∈ R) => a.exit (safe_front (a.fresh (mem_inter.mp hg).1)).clear)
  have hl : R.image f ⊆ L := image_subset_iff.mpr fun _ h =>
    a.first_site (mem_inter.mp h).1
      (a.sink_fixed (mem_inter.mp h).1 (.inl (mem_inter.mp h).2)) (hf _ h)
  have hi : ¬ Set.InjOn f (↑R : Set (Fin C.size)) := by
    intro he
    have h := (card_le_card hl).trans hd
    rw [card_image_of_injOn he] at h
    exact (by decide : ¬ 3 ≤ 2) (hc ▸ h)
  unfold Set.InjOn at hi
  push Not at hi
  obtain ⟨g,hg,h,hh,eq,ne⟩ := hi
  have hs := (safe_front (a.fresh (mem_inter.mp hg).1)).step (hf _ hg)
  obtain ⟨_,hp⟩ := a.two hs.clear.mass (hf _ hg)
    (show f g ∈ D.exits h by rw [eq];exact hf _ hh) (fun h => ne (Wire.gate.inj h.symm))
  exact ⟨_,hg,_,hh,ne,_,a.return_bit hg hp ▸ hp⟩

theorem fold (hs : Basin.homogeneous D V b) (hc : (F ∩ D.marks T).card = 3)
    (hd : (Quad.extra D P Y T b V F).card ≤ 2) :
    ∃ g h t q v, D.Fold k P X Y T b U V F g h t q v := by
  let R := F ∩ D.marks T
  obtain ⟨g,hg,h,hh,ne,q,hq⟩ := a.collide hc hd
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (R \ {g,h}).card by
    rw [card_sdiff_of_subset (insert_subset hg (singleton_subset_iff.mpr hh)),card_pair ne,hc]
    decide)
  obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
  simp only [mem_insert,mem_singleton,not_or] at hn
  have he : R = {g,h,t} := (eq_of_subset_of_card_le (insert_subset hg (insert_subset hh
    (singleton_subset_iff.mpr ht))) (by simp [hc,ne,Ne.symm hn.1,Ne.symm hn.2])).symm
  have fixed (r) (hr : r ∈ R) := a.sink_fixed (mem_inter.mp hr).1 (.inl (mem_inter.mp hr).2)
  obtain ⟨_,v,hv,hu,_⟩ := a.second_site (mem_inter.mp hg).1 (mem_inter.mp hh).1 ne
    (fixed _ hg) (fixed _ hh) hq.left hq.right
  have hq' := a.first_site (mem_inter.mp hg).1 (fixed _ hg) hq.left
  have ht' := safe_front (a.fresh (mem_inter.mp ht).1)
  have hl : Quad.extra D P Y T b V F = {q,v} :=
    (eq_of_subset_of_card_le (insert_subset hq' (singleton_subset_iff.mpr hv))
      (by rw [card_pair (exit_lt hu).ne];exact hd)).symm
  obtain ⟨u,he'⟩ := a.exit ht'.clear
  have hm := a.first_site (mem_inter.mp ht).1 (fixed _ ht) he'
  rw [hl] at hm
  have huv : u = v := by
    rcases mem_insert.mp hm with rfl|h
    · have hh := feeds he'
      simp [hq.deps,hn.1,hn.2] at hh
    exact mem_singleton.mp h
  subst u
  have hnq : t ≠ q := ne_of_mem_of_not_mem (a.fresh (mem_inter.mp ht).1)
    (mem_sdiff.mp (a.external (a.fresh (mem_inter.mp hg).1) hq.left)).2
  obtain ⟨_,hp⟩ := a.two (ht'.step he').clear.mass he' hu
    (fun e => hnq (Wire.gate.inj e.symm))
  exact ⟨_,_,_,_,_,a,hs,he,ne,hn.1,hn.2,hq,a.return_bit ht hp ▸ hp,hl⟩

end Pent

end QGCT.Quantum.Residual.Frame
