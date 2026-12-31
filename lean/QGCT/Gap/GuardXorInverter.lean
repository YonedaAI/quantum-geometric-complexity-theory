module

public import QGCT.Gap.GuardXorSlice

/-!
# A three-gate overhead requires at least two inversions

Five distinct binary gates disappear on a promised
slice. One conjunction or disjunction with the retained
inverter restores the selected old sign everywhere.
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

namespace Apex

variable {u v z : Wire (r+1)} {s : BitString r}



theorem corner_rows (z : Wire (r+1)) (c : Bool) :
    rows z c (corner r c) = corner r c := by simp [rows]

theorem Anchors.hit (H : Anchors p z g) (h : g s = true) (c : Bool) : rows z c s = s := by
  simp [rows,(H.forced h).down c]

theorem Anchors.survives (H : Anchors p z g) (hg : ¬Static g) (c : Bool) :
    ¬Flat (slice z c) (balancedLift g) := by
  obtain ⟨s,hs⟩ := nonstatic_values hg true
  intro h
  have he := (h s).trans (h (corner r c)).symm
  have hh : Pulse true s (balancedLift g) := by rw [← hs]; exact lifted _ _
  simp only [slice,Function.comp_apply,H.hit hs,corner_rows,
    hh.down,(H.positive c).up] at he
  cases c <;> contradiction

def restored (c : Bool) (x y : Wire r) : Wire r :=
  fun s => if x s = !c then y s else c

theorem Anchors.restore (H : Anchors p z g)
    (hy : y ∘ rows z c = balancedLift g ∘ slice z c) :
    restored c (z ∘ Xor.pin c) y = orient c g := by
  funext s
  by_cases h : z (Xor.pin c s) = !c
  · have hh := congrFun hy s
    simp only [slice,Function.comp_apply,rows,ite_eq_left h] at hh
    simp only [restored,Function.comp_apply,ite_eq_left h,hh]
    simp [orient,Xor.pin]
  have he : g s = false := by
    by_contra! hn
    exact h ((H.forced (Bool.eq_true_of_not_eq_false hn)).down _)
  simp [restored,h,orient,he]

theorem append_restored {q : Program signature r m} (hx : x ∈ available interpretation q)
    (hy : y ∈ available interpretation q) (c : Bool) :
    ∃ Q : Program signature r (m+1), restored c x y ∈ available interpretation Q := by
  cases c with
  | false =>
    obtain ⟨Q,_,h,_⟩ := meet_wire q hx hy
    have he : restored false x y = meetBit x y := by
      funext s
      change (if x s = !false then y s else false) = (x s && y s)
      cases x s <;> rfl
    exact ⟨Q,he.symm ▸ h⟩
  | true =>
    obtain ⟨Q,_,h,_⟩ := join_wire q hx hy
    have he : restored true x y = joinBit x y := by
      funext s
      change (if x s = !true then y s else true) = (x s || y s)
      cases x s <;> rfl
    exact ⟨Q,he.symm ▸ h⟩

theorem refund (H : Anchors p z g) (hg : ¬Static g) (c : Bool) :
    baseline g ∅ + (lost (Bad c) p).card ≤ k + 1 := by
  obtain ⟨j,Q,hz,hq,hj⟩ := sliced H.toLone (H.endpoints c) (H.live c)
  obtain ⟨y,hy,he⟩ := hq _ H.out (Or.inl (H.survives hg c))
  obtain ⟨W,hW⟩ := append_restored hz hy c
  rw [H.restore he] at hW
  have hl := (baseline_le g ∅ c).trans (poolCost_le W (Set.insert_subset hW (Set.empty_subset _)))
  omega

theorem two_inversions (hg : ¬Static g) (hp : balancedLift g ∈ available interpretation p)
    (hk : k ≤ baseline g ∅ + 3) : 2 ≤ p.cost notCost := by
  by_contra! h
  obtain ⟨z,hz,hr⟩ := rising hg hp
  have hs : solved g ∅ p := by
    apply Set.insert_subset hp
    rintro _ ⟨u,hu,rfl⟩
    exact (Set.notMem_empty _ hu).elim
  have hl (c) : ¬Flat (Xor.pin c) z := by
    obtain ⟨_,q,_,hq,_⟩ := optimal_projection hg hs hk c
    exact (hq z hz (rising_nonstatic hr)).1
  have H : Anchors p z g := ⟨⟨hz,by omega⟩,hl,hp⟩
  obtain ⟨c,hc⟩ := five H hg hk
  have := refund H hg c
  omega

end Apex


end Toggle

end QGCT.Gap.PairTests.Isolation.Guard
