module

public import QGCT.Gap.DenPayments

/-!
# Relabeling and adding unused inputs preserve both optima

This holds separately for every integer batch size, and
for every integer price budget. The circuit may use the
extra inputs freely.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Block

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m d b N a : ℕ} {F G : Family n} {H : Family m} {T : Triple n} {D : Pair n}

variable (e : Fin n ↪ Fin m)

def lift (k : ℕ) :
    {s : Finset (Fin n) // s.card = k} ↪ {s : Finset (Fin m) // s.card = k} where
  toFun s := ⟨s.val.map e,by rw [card_map,s.property]⟩
  inj' := fun _ _ he => Subtype.ext (map_inj.mp (congrArg Subtype.val he))

def embed (F : Family n) : Family m := F.map (lift e 3)

@[simp] theorem card_embed (F : Family n) : (embed e F).card = F.card := card_map _

theorem lift_hit (T : Triple n) (D : Pair n) :
    Hit (lift e 3 T) (lift e 2 D) ↔ Hit T D := map_subset_map

theorem lift_eligible (T : Triple n) :
    eligible (lift e 3 T) = (eligible T).map (lift e 2) := by
  ext D
  rw [mem_map,mem_eligible]
  constructor
  · intro h
    obtain ⟨s,hs,he⟩ := subset_map_iff.mp (show D.val ⊆ T.val.map e from h)
    have hc := D.property
    rw [he,card_map] at hc
    exact ⟨⟨s,hc⟩,mem_eligible.mpr hs,Subtype.ext he.symm⟩
  rintro ⟨d,hd,rfl⟩
  exact (lift_hit e _ _).mpr (mem_eligible.mp hd)

theorem lift_active (F : Family n) : active (embed e F) = (active F).map (lift e 2) := by
  ext D
  rw [mem_active,mem_map]
  constructor
  · rintro ⟨T,ht,hd⟩
    obtain ⟨t,ht',rfl⟩ := mem_map.mp ht
    rw [← mem_eligible,lift_eligible,mem_map] at hd
    obtain ⟨d,hd,rfl⟩ := hd
    exact ⟨d,mem_active.mpr ⟨t,ht',mem_eligible.mp hd⟩,rfl⟩
  rintro ⟨d,hd,rfl⟩
  obtain ⟨t,ht,h⟩ := mem_active.mp hd
  exact ⟨_,mem_map.mpr ⟨t,ht,rfl⟩,(lift_hit e _ _).mpr h⟩

theorem lift_count (u : Pairs n) (T : Triple n) :
    multiplicity (lift e 3 T) (u.map (lift e 2)) = multiplicity T u := by
  rw [multiplicity,Multiset.countP_map,← Multiset.countP_eq_card_filter]
  exact Multiset.countP_congr rfl fun D _ => propext (lift_hit e T D)

theorem lift_integer (F : Family n) (N : ℕ) : integerCost (embed e F) N = integerCost F N := by
  apply le_antisymm
  · obtain ⟨u,hu,he⟩ := integer_attained F N
    have hm : Covers (embed e F) N (u.map (lift e 2)) := by
      intro T ht
      obtain ⟨t,ht',rfl⟩ := mem_map.mp ht
      rw [lift_count]
      exact hu t ht'
    exact hm.integer_upper.trans_eq (by rw [Multiset.card_map,he])
  obtain ⟨u,hu,he⟩ := integer_attained (embed e F) N
  let w (D : Pair n) := u.count (lift e 2 D)
  have hw : Covers F N (pack w) := by
    intro T ht
    refine (hu _ (mem_map.mpr ⟨T,ht,rfl⟩)).trans_eq ?_
    rw [← sum_count_eligible,lift_eligible,sum_map,multiplicity_pack]
  refine hw.integer_upper.trans ?_
  rw [card_pack,← he,← sum_count]
  unfold w
  rw [← sum_map (f := fun D => u.count D) (e := lift e 2)]
  exact sum_le_sum_of_subset (subset_univ _)

theorem lift_batch (F : Family n) (N : ℕ) :
    batchCost (outputs (embed e F)) N = batchCost (outputs F) N := by
  rw [integer_exact,integer_exact,lift_integer,card_embed]

theorem lift_maximum (F : Family n) :
    maximumPrice (outputs (embed e F)) = maximumPrice (outputs F) := by
  refine tendsto_nhds_unique (average_tendsto_price _) ?_
  simpa only [lift_batch] using average_tendsto_price (outputs F)

theorem lift_capacity (w : Triple m → ℕ) :
    Capacity (embed e F) b w ↔ Capacity F b (fun T => w (lift e 3 T)) := by
  have he (D : Pair n) : pairLoad (embed e F) w (lift e 2 D) =
      pairLoad F (fun T => w (lift e 3 T)) D := by
    simp only [pairLoad,embed,sum_map,lift_hit]
  refine ⟨fun h D => (he D).ge.trans (h _),?_⟩
  intro h d
  by_cases hd : d ∈ active (embed e F)
  · rw [lift_active] at hd
    obtain ⟨D,_,rfl⟩ := mem_map.mp hd
    rw [he]
    exact h _
  rw [inactive_zero _ hd]
  exact Nat.zero_le _

theorem lift_pays : Pays (embed e F) b a ↔ Pays F b a := by
  simp only [pays_iff,lift_capacity,card_embed]
  simp only [embed,sum_map]
  refine ⟨fun ⟨w,h,he⟩ => ⟨_,h,he⟩,?_⟩
  rintro ⟨w,h,he⟩
  exact ⟨Function.extend (lift e 3) w (fun _ => 0),by
    simpa only [(lift e 3).injective.extend_apply] using And.intro h he⟩

theorem lift_attains (hb : 0 < b) : Attains (embed e F) b ↔ Attains F b := by
  simp only [attains_iff hb,lift_pays,lift_maximum]

end QGCT.Gap.Cover.Block
