module

public import QGCT.Gap.GuardXorWitness

/-!
# A two-polarity pair has to be computed strictly early

In a tie for one output, neither sign can appear before
the last gate of a minimum program. A complementary pair
must therefore be ready at least one gate earlier.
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

namespace Toggle

open BooleanSemantics
open QGCT.Gap.PairTests.Isolation.Xor (orient)

variable {p : Program signature (r+1) k} {a : BitString r} {w : Wire (r+1)}
  {c : Bool} {x y : Wire r} {ρ : BitString r → BitString n}


def Literal (u : Wire r) := ∃ i : Fin r, ∃ b, u = orient b (source i)

theorem negated_ne (u : Wire r) : u ≠ Bool.not ∘ u := by
  intro h
  have he := congrFun h (ground r)
  simp at he

theorem empty_input {q : Program signature r 0} (h : x ∈ available interpretation q) :
    ∃ i : Fin r, x = source i := by
  obtain ⟨i,rfl⟩ := h
  cases i with
  | input j => exact ⟨j,rfl⟩
  | gate j => exact Fin.elim0 j

theorem gapless {q : Program signature r k} (hx : x ∈ available interpretation q)
    (hy : Bool.not ∘ x ∈ available interpretation q) :
    0 < k := by
  by_contra! he
  have he' : k = 0 := by omega
  subst k
  obtain ⟨i,rfl⟩ := empty_input hx
  obtain ⟨j,h⟩ := empty_input hy
  exact Bool.noConfusion (congrFun h (ground r))

theorem different {q : Program signature r k} {l : Line signature r k}
    (hx : x ∈ available interpretation (q.gate l)) (hy : y ∈ available interpretation (q.gate l))
    (h : x ≠ y) : x ∈ available interpretation q ∨ y ∈ available interpretation q := by
  rcases Set.mem_insert_iff.mp (available_step q l hx) with rfl|hx
  · rcases Set.mem_insert_iff.mp (available_step q l hy) with rfl|hy
    · exact (h rfl).elim
    exact Or.inr hy
  exact Or.inl hx

theorem early {q : Program signature r k} (hx : x ∈ available interpretation q)
    (hy : Bool.not ∘ x ∈ available interpretation q) (hg : g ∈ available interpretation q)
    (h : k ≤ poolCost {g}) (ht : k ≤ poolCost {Bool.not ∘ g}) :
    poolCost {x, Bool.not ∘ x} < k := by
  cases q with
  | empty => exact (Nat.lt_irrefl 0 (gapless hx hy)).elim
  | @gate k q l =>
    have no : g ∉ available interpretation q := by
      intro h'
      have := poolCost_le q (Set.singleton_subset_iff.mpr h')
      omega
    have opp : Bool.not ∘ g ∉ available interpretation q := by
      intro h'
      have := poolCost_le q (Set.singleton_subset_iff.mpr h')
      omega
    have hne : g ≠ x := by
      rintro rfl
      exact (different hx hy (negated_ne _)).elim no opp
    have hne' : g ≠ Bool.not ∘ x := by
      rintro rfl
      rw [show Bool.not ∘ (Bool.not ∘ x) = x by funext s; simp] at opp
      exact (different hx hy (negated_ne _)).elim opp no
    exact Nat.lt_succ_of_le (poolCost_le q (Set.insert_subset
      ((different hg hx hne).resolve_left no)
      (Set.singleton_subset_iff.mpr ((different hg hy hne').resolve_left no))))

theorem strict_pair (h : PairAt g ∅ x)
    (ht : poolCost {g} ≤ poolCost {Bool.not ∘ g}) :
    poolCost {x, Bool.not ∘ x} < poolCost {g} := by
  unfold PairAt at h
  rw [show insert g (∅ : Pool r) = {g} by simp] at h
  obtain ⟨_,q,hg,hx,hy⟩ := h
  exact early (q:=q) (x:=x) (g:=g) hx hy (hg (Set.mem_singleton _)) le_rfl ht

theorem literal (h : poolCost {x, Bool.not ∘ x} ≤ 1) : Literal x := by
  obtain ⟨q,hq⟩ := poolCost_spec ({x, Bool.not ∘ x} : Pool r)
  generalize hk : poolCost ({x, Bool.not ∘ x} : Pool r) = k at q hq h
  have hx := hq (Set.mem_insert _ _)
  have hy := hq (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  cases q with
  | empty => exact (Nat.lt_irrefl 0 (gapless hx hy)).elim
  | @gate k p l =>
    have he : k = 0 := by omega
    subst k
    rcases different hx hy (negated_ne x) with h'|h'
    · obtain ⟨i,rfl⟩ := empty_input h'
      exact ⟨i,false,(Xor.orient_zero _).symm⟩
    obtain ⟨i,he⟩ := empty_input h'
    exact ⟨i,true,by rw [← he]; funext s; simp [orient]⟩

theorem incomparable (hx : Literal x) (hy : Literal y) : ¬x < y := by
  obtain ⟨i,a,rfl⟩ := hx
  obtain ⟨j,b,rfl⟩ := hy
  intro h
  have hh (s : BitString r) := h.le s
  cases a <;> cases b
  · have h' : i = j := by
      by_contra he
      have := hh (fun p => decide (p = i))
      simp [orient,source,Ne.symm he] at this
      exact (by decide : ¬true ≤ false) this
    exact h.ne (by rw [h'])
  · have := hh (fun _ => true)
    simp [orient,source] at this
    exact (by decide : ¬true ≤ false) this
  · have := hh (fun _ => false)
    simp [orient,source] at this
    exact (by decide : ¬true ≤ false) this
  have h' : i = j := by
    by_contra he
    have := hh (fun p => decide (p = j))
    simp [orient,source,he] at this
    exact (by decide : ¬true ≤ false) this
  exact h.ne (by rw [h'])

theorem small (hg : ¬Static g)
    (h : min (poolCost {g}) (poolCost {Bool.not ∘ g}) ≤ 2) :
    poolCost {balancedLift g} = min (poolCost {g}) (poolCost {Bool.not ∘ g}) + 4 := by
  suffices he : poolCost (Xor.pending g ∅ 1) = baseline g ∅ + 4 by
    simpa [Xor.pending,baseline,maskParity] using he
  apply exact_of hg
  intro ht
  simp only [show ∀ z : Wire r, insert z (∅ : Pool r) = {z} from fun z => by simp] at ht
  rintro ⟨x,y,hx,hy,hle⟩
  have hx' := strict_pair hx ht.le
  have hy' := strict_pair hy (by
    rw [show Bool.not ∘ (Bool.not ∘ g) = g by funext s; simp]
    exact ht.ge)
  exact incomparable (literal (by omega)) (literal (by omega)) hle


end Toggle

end QGCT.Gap.PairTests.Isolation.Guard
