module

public import QGCT.Cuts.Fill

/-!
# A local certificate that the full updated pool is present
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

variable {i : ℕ} {b : BooleanFunction n} {z : Draws n i} {r : Row n}

theorem agrees_mix (hb : Match R b (flag {x})) {f : BooleanFunction n}
    (ht : B ⊆ R ∩ H) (hf : Match (R ∩ H) f (flag B)) :
    Match R (mix H b f) (flag (insert x B)) := by
  intro y hy
  by_cases he : y ∈ H
  · have hu := hf y (mem_inter.mpr ⟨hy,he⟩)
    simp [mix,part,hb y hy,hu,flag,he]
  have hne : y ∉ B := fun h => he (mem_inter.mp (ht h)).2
  simp [mix,part,hb y hy,flag,he,hne]

theorem full_load (hr : r.points ⊆ R) (hb : Match R b (flag {x}))
    (hc : Complete (R ∩ H) z) :
    r.value (ground (insert x (R ∩ H))) ≤ r.value (loadSet H b z univ) := by
  have hs : ground H ⊆ loadSet H b z univ := fun _ h => Or.inl (Set.mem_insert_of_mem _ h)
  apply covers
  rintro f (hf|⟨T,hT,rfl⟩)
  · exact ⟨f,hs (free H hf),fun _ _ => rfl⟩
  have ht : T ∈ (insert x (R ∩ H)).powerset := mem_powerset.mpr hT
  rw [powerset_insert] at ht
  rcases mem_union.mp ht with h|h
  · exact ⟨_,hs (flag_mem ((mem_powerset.mp h).trans inter_subset_right)),fun _ _ => rfl⟩
  obtain ⟨B,hB,rfl⟩ := mem_image.mp h
  obtain ⟨j,hj⟩ := hc B hB
  refine ⟨mix H b (z j),Or.inr ⟨j,mem_univ _,rfl⟩,fun y hy => ?_⟩
  exact (agrees_mix hb (mem_powerset.mp hB) hj y (hr hy)).symm

def delta (r : Row n) (R H : Finset (BitString n)) (x : BitString n) :=
  r.value (ground (insert x (R ∩ H))) - amount r H {x}

theorem delta_pos (hr : r.points ⊆ R) (hx : x ∈ R \ H) : 0 ≤ delta r R H x := by
  have hh : insert x (R ∩ H) = R ∩ insert x H := by
    ext y
    by_cases h : y = x
    · simp [h,(mem_sdiff.mp hx).1]
    simp [h]
  rw [delta,hh,← restrict_ground r hr]
  exact sub_nonneg.mpr (r.mono (Set.insert_subset
    (flag_mem (singleton_subset_iff.mpr (mem_insert_self _ _))) (growth (subset_insert _ _))))

theorem delta_le (hr : r.points ⊆ R) (hb : Match R b (flag {x})) (hc : Complete (R ∩ H) z) :
    delta r R H x ≤ increase r H b z := by
  rw [increase,r.agree _ (fun y hy => hb y (hr hy))]
  exact sub_le_sub (full_load hr hb hc) le_rfl

end QGCT.Cuts
