module

public import QGCT.Gap.DenApart

/-!
# Independence of price certificates at every integer budget

Pairwise disjoint support allows the two optimal integral
packings to be combined. Conversely, every packing splits
into two feasible packings at the same budget.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Block

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m d b N a : ℕ} {F G : Family n} {H : Family m} {T : Triple n} {D : Pair n}

def Pays (F : Family n) (b a : ℕ) :=
  ∃ p : SubmodPrice n b, a ≤ p.value (outputs F)

def Attains (F : Family n) (b : ℕ) :=
  ∃ p : SubmodPrice n b, (p.value (outputs F) : ℝ) / b = maximumPrice (outputs F)

theorem pays_iff :
    Pays F b a ↔ ∃ w, Capacity F b w ∧ a ≤ F.card*b + ∑ T ∈ F, w T := price_iff_pack _ _ _

theorem Pays.le (h : Pays F b a) (hb : 0 < b) :
    (a : ℝ) / b ≤ maximumPrice (outputs F) := by
  obtain ⟨p,hp⟩ := h
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hp) (Nat.cast_nonneg _)).trans
    (price_le_maximum p hb _)

theorem attains_iff (hb : 0 < b) :
    Attains F b ↔ ∃ a, Pays F b a ∧ (a : ℝ) / b = maximumPrice (outputs F) := by
  refine ⟨fun ⟨p,hp⟩ => ⟨_,⟨p,le_rfl⟩,hp⟩,?_⟩
  rintro ⟨a,⟨p,hp⟩,he⟩
  refine ⟨p,le_antisymm (price_le_maximum p hb _) ?_⟩
  rw [← he]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hp) (Nat.cast_nonneg _)

theorem inactive_zero (w : Triple n → ℕ) (h : D ∉ active F) : pairLoad F w D = 0 :=
  sum_eq_zero fun T ht => ite_eq_right (fun hd => h (mem_active.mpr ⟨T,ht,hd⟩))

theorem capacity_congr {u v : Triple n → ℕ} (h : Capacity F b u)
    (hv : ∀ T ∈ F, v T = u T) : Capacity F b v := by
  intro D
  refine le_trans (le_of_eq ?_) (h D)
  rw [pairLoad_eq,pairLoad_eq]
  exact sum_congr rfl fun T ht => hv T (mem_filter.mp ht).1

variable (h : Apart F G)
include h

theorem Apart.merge {w : Triple n → ℕ} (hf : Capacity F b w) (hg : Capacity G b w) :
    Capacity (F ∪ G) b w := by
  intro D
  change (∑ T ∈ F ∪ G, if Hit T D then w T else 0) ≤ b
  rw [sum_union h.disjoint]
  change pairLoad F w D + pairLoad G w D ≤ b
  by_cases hd : D ∈ active F
  · rw [inactive_zero w (show D ∉ active G from disjoint_left.mp h hd),add_zero]
    exact hf D
  rw [inactive_zero w hd,zero_add]
  exact hg D

theorem Apart.pays :
    Pays (F ∪ G) b a ↔ ∃ l r, Pays F b l ∧ Pays G b r ∧ a ≤ l+r := by
  simp only [pays_iff]
  constructor
  · rintro ⟨w,hw,he⟩
    refine ⟨_,_,⟨w,hw.restrict subset_union_left,le_rfl⟩,⟨w,hw.restrict subset_union_right,le_rfl⟩,?_⟩
    rw [sum_union h.disjoint,card_union_of_disjoint h.disjoint,add_mul] at he
    omega
  rintro ⟨l,r,⟨u,hu,hl⟩,⟨v,hv,hr⟩,he⟩
  let w (T : Triple n) := if T ∈ F then u T else v T
  have hf (T : Triple n) (ht : T ∈ F) : w T = u T := by simp [w,ht]
  have hg (T : Triple n) (ht : T ∈ G) : w T = v T := by
    simp [w,show T ∉ F from disjoint_left.mp h.disjoint.symm ht]
  refine ⟨w,h.merge (capacity_congr hu hf) (capacity_congr hv hg),?_⟩
  rw [sum_union h.disjoint,card_union_of_disjoint h.disjoint,add_mul,
    sum_congr rfl hf,sum_congr rfl hg]
  exact he.trans ((Nat.add_le_add hl hr).trans_eq (add_add_add_comm _ _ _ _))

theorem Apart.attains (hb : 0 < b) :
    Attains (F ∪ G) b ↔ Attains F b ∧ Attains G b := by
  simp only [attains_iff hb,h.pays,h.maximum]
  constructor
  · rintro ⟨a,⟨l,r,hl,hr,he⟩,ha⟩
    have hle : (a:ℝ)/b ≤ (l:ℝ)/b + (r:ℝ)/b := by
      rw [← add_div,← Nat.cast_add]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (Nat.cast_nonneg _)
    have := hl.le hb
    have := hr.le hb
    exact ⟨⟨l,hl,by linarith⟩,⟨r,hr,by linarith⟩⟩
  rintro ⟨⟨l,hl,he⟩,⟨r,hr,hf⟩⟩
  exact ⟨l+r,⟨l,r,hl,hr,le_rfl⟩,by rw [Nat.cast_add,add_div,he,hf]⟩

end QGCT.Gap.Cover.Block
