module

public import QGCT.Gap.GuardTransfer

/-!
# A two-gate refund from opposite comparison outputs

One binary line disappears because the conjunction
itself becomes constant. A second line disappears
because an auxiliary output depends on the address
and still varies after the address has been fixed.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

open QGCT.Gap.PairTests.Isolation.Xor (Moves)

variable {p : Program signature (r+1) k} {a : BitString r} {w : Wire (r+1)}


theorem moving_drop (hw : w ∈ available interpretation p) (hs : Moves w a)
    (hl : ¬Flat (Xor.pin false) w) :
    ∃ z ∈ (drops (Xor.pin false) p).erase (fun _ => false), ¬Flat (Xor.pin false) z := by
  obtain ⟨P,hP⟩ := traced (ρ:=Xor.pin false) p Finset.Subset.rfl
  have hh : ¬Flat (Xor.pin false) (normalize w) := fun h => hl (flat_normalize.mp h)
  have hn : normalize w ≠ (fun _ => false) := by
    intro h
    exact hh (static_flat ⟨_,h⟩ _)
  have hm : Moves (normalize w) a := by simpa [Moves,normalize] using hs
  let E := P.all.filter (fun z => ¬Flat (Xor.pin false) z ∧ Moves z a)
  obtain ⟨z,hz,hmin⟩ := E.exists_min_image P.rank
    ⟨_,mem_filter.mpr ⟨(hP _ hw).resolve_left hn,hh,hm⟩⟩
  obtain ⟨hz,hf,hm⟩ := mem_filter.mp hz
  have hg : z ∈ P.gates := by
    apply (P.mem_all.mp hz).resolve_left
    intro hb
    obtain ⟨i,rfl⟩ := mem_base.mp hb
    cases i using Fin.cases with
    | zero => exact hf (Xor.source_flat _)
    | succ i => exact hm (by simp [source,Xor.pin])
  obtain ⟨x,y,_,he,hs,hn',hd⟩ := P.valid _ hg
  refine ⟨z,mem_erase.mpr ⟨hn',hd ?_⟩,hf⟩
  have first (u) (hu : u ∈ P.args z) (hm : Moves u a) : Flat (Xor.pin false) u := by
    by_contra h
    exact (P.lower hg hu).not_ge
      (hmin _ (mem_filter.mpr ⟨P.source hg hu,h,hm⟩))
  right
  rcases hs.dep _ _ hm with hx|hy
  · exact Or.inl (first x (by simp [he]) hx)
  exact Or.inr (first y (by simp [he]) hy)

def low (g : Wire r) : Wire (r+1) := fun s => s 0 && g (Fin.tail s)

def high (g : Wire r) : Wire (r+1) := fun s => s 0 || g (Fin.tail s)

@[simp] theorem low_pin (g : Wire r) (b : Bool) (a : BitString r) :
    low g (Xor.pin b a) = (b && g a) := by simp [low,Xor.pin]

@[simp] theorem high_pin (g : Wire r) (b : Bool) (a : BitString r) :
    high g (Xor.pin b a) = (b || g a) := by simp [high,Xor.pin]

theorem low_exposed (g : Wire r) : Exposed (full (low g)) := by
  intro s
  change low g (Xor.pin false s) = false
  simp

theorem low_live (hg : ¬Static g) : ¬Static (low g) := by
  obtain ⟨s,hs⟩ := nonstatic_values hg true
  rintro ⟨b,hb⟩
  have h := (congrFun hb (Xor.pin false s)).trans (congrFun hb (Xor.pin true s)).symm
  simp [hs] at h

theorem low_external (hg : ¬Static g) : low g ∉ base (r+1) := by
  obtain ⟨s,hs⟩ := nonstatic_values hg false
  obtain ⟨a,ha⟩ := nonstatic_values hg true
  intro h
  obtain ⟨i,he⟩ := mem_base.mp h
  cases i using Fin.cases with
  | zero =>
    have hh := congrFun he (Xor.pin true s)
    simp [source,low,Xor.pin,hs] at hh
  | succ i =>
    have hh := (congrFun he (Xor.pin false a)).symm.trans
      ((show source i.succ (Xor.pin false a) = source i.succ (Xor.pin true a) by
        simp [source,Xor.pin]).trans (congrFun he (Xor.pin true a)))
    simp [ha] at hh

theorem low_drop (hg : ¬Static g) (hp : low g ∈ available interpretation p) :
    low g ∈ (drops (Xor.pin false) p).erase (fun _ => false) := by
  obtain ⟨P,hP⟩ := traced (ρ:=Xor.pin false) p Finset.Subset.rfl
  have h := hP _ hp
  rw [normalized_eq (show low g (ground (r+1)) = false by simp [low,ground])] at h
  have hn : low g ≠ (fun _ => false) := fun hh => low_live hg ⟨_,hh⟩
  have hl : low g ∈ P.gates := (P.mem_all.mp (h.resolve_left hn)).resolve_left (low_external hg)
  obtain ⟨x,y,_,_,_,_,hd⟩ := P.valid _ hl
  exact mem_erase.mpr ⟨hn,hd (Or.inl (by intro s; simp))⟩

end QGCT.Gap.PairTests.Isolation.Guard
