module

public import QGCT.Gap.GuardCompareRecover

/-!
# Replacing one output of an arbitrary circuit

The distinguished original output need no longer be
returned. Replace it by its two comparisons with one
fresh bit and extend the lower comparison by fresh
seven-bit terms. Keep every other output in the pool.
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


def replace (g : Wire r) (U : Pool r) (m : ℕ) : Pool (r+1+7*m) :=
  attach (low g) (sides g U) m

def tolls (m : ℕ) : ℕ := 2 + 11*m

structure SortChecks (g : Wire r) (U : Pool r) (m : ℕ) (q : Program signature (r+1+7*m) k) :
    Prop where
  tests : Solves (expand (full (low g)) m) (along (sides g (varying U)) m) q
  constants : colors U ⊆ colors (available interpretation q)

theorem sorts {q : Program signature (r+1+7*m) k}
    (hq : replace g U m ⊆ available interpretation q) : SortChecks g U m q := by
  constructor
  · refine Solves.of_subset ((passes_full (low g)).chain m) ?_
    apply Set.Subset.trans _ hq
    have hv : varying U ⊆ U := fun _ h => h.1
    have hh : copies (varying U) ⊆ copies U := Set.image_mono hv
    have hs : sides g (varying U) ⊆ sides g U :=
      Set.insert_subset (Set.mem_insert _ _) (hh.trans (Set.subset_insert _ _))
    exact Set.insert_subset (Set.mem_insert _ _) ((along_mono hs m).trans (Set.subset_insert _ _))
  intro b hb
  have hw : (fun _ => b) ∈ sides g U :=
    Set.mem_insert_of_mem _ ⟨_,mem_colors.mp hb,rfl⟩
  exact mem_colors.mpr (hq (Set.mem_insert_of_mem _ (along_constant hw _)))

theorem SortChecks.recover (hg : ¬Static g) {q : Program signature (r+1+7*m) k}
    (hq : SortChecks g U m q) :
    ∃ j, ∃ t : Program signature r j, insert g U ⊆ available interpretation t ∧
      j + tolls m ≤ k ∧ t.cost bcost + tolls m ≤ q.cost bcost ∧ t.cost notCost ≤ q.cost notCost := by
  obtain ⟨v,s,hs,hb,hn,hk⟩ := reserve q
  have hz := both_full (low_live hg)
  have hu := sides_active hg (moving U)
  have hh := keep (hz.expand m) (hu.many m) hq.tests hs
  obtain ⟨l,t,ht,hk',hb',hn'⟩ := inverse hz hu hh
  obtain ⟨j,p,hp,hk'',hb'',hn''⟩ := compare_recover hg (moving U) ht
  obtain ⟨w,hw,hs,hb₃,hn₃⟩ := append_colors (colors U) p
  have := card_le_card hq.constants
  unfold tolls
  refine ⟨_,w,Set.insert_subset (hw (hp (Set.mem_insert _ _))) ?_,by omega,by omega,by omega⟩
  intro u hu
  by_cases he : Static u
  · obtain ⟨b,rfl⟩ := he
    exact hs b (mem_colors.mpr hu)
  exact hw (hp (Set.mem_insert_of_mem _ ⟨hu,he⟩))

theorem compare_forward {q : Program signature r k} (hq : insert g U ⊆ available interpretation q) :
    ∃ p : Program signature (r+1) (k+2), insert (low g) (sides g U) ⊆ available interpretation p ∧
      ∀ w, p.cost w = q.cost w + w .and + w .or := by
  obtain ⟨a,ha,hc⟩ := copy_all hq
  have hx : address r ∈ available interpretation a := ha (Set.mem_insert _ _)
  have hg : g ∘ Fin.tail ∈ available interpretation a :=
    ha (Set.mem_insert_of_mem _ ⟨g,Set.mem_insert _ _,rfl⟩)
  obtain ⟨b,hb,hb',hb''⟩ := meet_wire a hx hg
  obtain ⟨p,hp,hp',hp''⟩ := join_wire b (hb hx) (hb hg)
  refine ⟨p,Set.insert_subset (hp hb') (Set.insert_subset hp' ?_),fun w => by rw [hp'',hb'',hc]⟩
  rintro _ ⟨w,hw,rfl⟩
  exact hp (hb (ha (Set.mem_insert_of_mem _ ⟨w,Set.mem_insert_of_mem _ hw,rfl⟩)))

theorem replace_forward (m : ℕ) {q : Program signature r k}
    (hq : insert g U ⊆ available interpretation q) :
    ∃ p : Program signature (r+1+7*m) (k+tolls m), replace g U m ⊆ available interpretation p ∧
      p.cost bcost = q.cost bcost + tolls m ∧ p.cost notCost = q.cost notCost := by
  obtain ⟨t,ht,hc⟩ := compare_forward hq
  obtain ⟨p,hp,hb,hn⟩ := attach_forward m ht
  unfold tolls
  rw [← add_assoc]
  refine ⟨p,hp,?_,?_⟩
  · rw [hb,hc,← add_assoc]
    rfl
  rw [hn,hc]
  rfl

theorem replace_resources (hg : ¬Static g) (U : Pool r) (m k b t : ℕ) :
    Resources (replace g U m) (k+tolls m) (b+tolls m) t ↔ Resources (insert g U) k b t := by
  constructor
  · rintro ⟨j,q,hq,hk,hb,ht⟩
    obtain ⟨l,p,hp,hk',hb',ht'⟩ := SortChecks.recover hg (sorts hq)
    exact ⟨l,p,hp,by omega,by omega,ht'.trans ht⟩
  rintro ⟨j,p,hp,hk,hb,ht⟩
  obtain ⟨q,hq,hb',ht'⟩ := replace_forward m hp
  exact ⟨_,q,hq,by omega,by omega,ht'.le.trans ht⟩

theorem replace_exact (hg : ¬Static g) (U : Pool r) (m : ℕ) :
    poolCost (replace g U m) = poolCost (insert g U) + tolls m := by
  apply le_antisymm
  · obtain ⟨p,hp⟩ := poolCost_spec (insert g U)
    obtain ⟨q,hq,_⟩ := replace_forward m hp
    exact poolCost_le q hq
  obtain ⟨q,hq⟩ := poolCost_spec (replace g U m)
  obtain ⟨j,p,hp,hk,_⟩ := SortChecks.recover hg (sorts hq)
  exact (Nat.add_le_add_right (poolCost_le p hp) _).trans hk

theorem SortChecks.optimal (hg : ¬Static g) {q : Program signature (r+1+7*m) k} (hq : SortChecks g U m q) :
    poolCost (replace g U m) ≤ k := by
  rw [replace_exact hg]
  obtain ⟨j,p,hp,hk,_⟩ := hq.recover hg
  exact (Nat.add_le_add_right (poolCost_le p hp) _).trans hk

end QGCT.Gap.PairTests.Isolation.Guard
