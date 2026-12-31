module

public import QGCT.Gap.DirectTrack

/-!
# Accounting during restriction

A gate with two live parents costs one gate and, if it
becomes inactive, at most one detector. Primaries fixed by the promise
serve as free detectors. All other gates
have zero cost in the restricted computation.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {D : BitString n → Prop} {P : Scheme D} {x y z f : Wire n} {i j : Fin n}
  {s t a b : BitString n}

variable {r : ℕ} {S T : Pool r} {u v w : Wire r} {W : Finset (Wire r)} {G : Finset (Wire n)}

variable {ρ : Slice n r}

def toll (ρ : Slice n r) (P : Scheme D) (z : Wire n) :=
  if ∀ x ∈ P.args z, ρ.Live x then if ρ.Live z then 1 else 2 else 0

theorem initial (ρ : Slice n r) : Accounts ρ ∅ ρ.hidden.card := by
  let S : Pool r := {u | u ∈ base r ∨ ∃ c, u = fun _ => c}
  have hb (i : Fin r) : source i ∈ S := Or.inl (mem_base.mpr ⟨_,rfl⟩)
  have hc (c : Bool) : (fun _ => c) ∈ S := Or.inr ⟨_,rfl⟩
  let W := ρ.hidden.image source
  have hw : ∀ w ∈ W, w ∈ S := by
    intro w h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hb _
  have hs (s) (hs : ρ.dark s) : DetectorsQuiet W s := by
    intro w h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2 s hs
  refine ⟨S,W,0,⟨hc,hw,hs,?_,?_⟩,
    ⟨Net.empty _ _,?_,le_rfl⟩,by rw [Nat.zero_add]; exact card_image_le⟩
  · intro x hx hh s hq
    rw [union_empty] at hx
    obtain ⟨i,rfl⟩ := mem_base.mp hx
    rcases ρ.inputs i with ⟨c,hc⟩|⟨j,_,hj⟩
    · exact (hc s).trans (hc _).symm
    have hm : j ∈ ρ.hidden := mem_filter.mpr ⟨mem_univ _,fun a ha => by
      simpa [source,hj,ground] using hh a ha⟩
    simpa only [source,hj] using hq _ (mem_image_of_mem source hm)
  · intro x hx
    rw [union_empty] at hx
    obtain ⟨i,rfl⟩ := mem_base.mp hx
    rcases ρ.inputs i with ⟨c,hc'⟩|⟨j,_,hj⟩
    · exact ⟨_,hc c,fun s _ => (hc' s).symm⟩
    exact ⟨_,hb j,fun s _ => (hj s).symm⟩
  intro u hu
  rcases hu with hp|⟨c,rfl⟩
  · obtain ⟨i,rfl⟩ := mem_base.mp hp
    exact Or.inr (by rw [normalized_input]; exact Net.inp _ (mem_base.mpr ⟨i,rfl⟩))
  exact Or.inl (by funext a; simp [normalize])

theorem Accounts.step (h : Accounts ρ G k) (hg : z ∈ P.gates)
    (he : ∀ w ∈ P.args z, w ∈ base n ∪ G) :
    Accounts ρ (insert z G) (k + toll ρ P z) := by
  obtain ⟨S,W,m,ht,hr,hm⟩ := h
  obtain ⟨x,y,_,ha,hh⟩ := P.valid _ hg
  have hx := he x (by simp [ha])
  have hy := he y (by simp [ha])
  obtain ⟨u,hu,eu,cu⟩ := ht.pick hx
  obtain ⟨v,hv,ev,cv⟩ := ht.pick hy
  obtain ⟨F,hF,α,c,hc⟩ := table hh
  let w := fun a => F (u a) (v a)
  have hw (s) (hs : DetectorsQuiet W s) : w s = z (ρ.map s) := by
    simp only [w,eu _ hs,ev _ hs,hF]
  have hrec := Record.simulate hr hu hv hc (ρ.Live x) (ρ.Live y) cu cv
  have hcharge : toll ρ P z = if ρ.Live x ∧ ρ.Live y then if ρ.Live z then 1 else 2 else 0 := by
    simp [toll,ha]
  rw [hcharge]
  by_cases hp : ρ.Live x ∧ ρ.Live y
  · rw [ite_eq_left hp] at hrec ⊢
    by_cases he : ρ.Live z
    · rw [ite_eq_left he]
      exact ⟨_,W,m+1,ht.extend hw (fun h => (he h).elim),hrec,by omega⟩
    rw [ite_eq_right he]
    have hb := card_insert_le w W
    exact ⟨_,_,m+1,ht.detect hw (by_contra he),hrec,by omega⟩
  rw [ite_eq_right hp] at hrec ⊢
  exact ⟨_,W,m,ht.extend hw (ht.save hx hy hh.dep hp),hrec,by omega⟩

theorem track_closed (ρ : Slice n r) (P : Scheme D) (h : G ⊆ P.gates)
    (hc : ∀ z ∈ G, ∀ w ∈ P.args z, w ∈ base n ∪ G) :
    Accounts ρ G (ρ.hidden.card + ∑ z ∈ G, toll ρ P z) := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    rcases G.eq_empty_or_nonempty with rfl|he
    · rw [sum_empty]; exact initial ρ
    obtain ⟨z,hz,hm⟩ := G.exists_max_image P.rank he
    have hh (x) (hx : x ∈ G) (w) (hw : w ∈ P.args x) : w ∈ base n ∪ G.erase z := by
      have hn : w ≠ z := fun he => (P.lower (h hx) hw).not_ge
        ((hm _ hx).trans (congrArg P.rank he.symm).le)
      exact mem_union.mpr ((mem_union.mp (hc _ hx _ hw)).imp_right
        (fun ha => mem_erase.mpr ⟨hn,ha⟩))
    have hp := ih (G.erase z) (erase_ssubset hz) ((erase_subset _ _).trans h)
      (fun x hx => hh x (mem_erase.mp hx).2)
    have ha := hp.step (h hz) (hh z hz)
    rwa [insert_erase hz,Nat.add_assoc,sum_erase_add _ _ hz] at ha

theorem track (ρ : Slice n r) (P : Scheme D) :
    Accounts ρ P.gates (ρ.hidden.card + ∑ z ∈ P.gates, toll ρ P z) :=
  track_closed ρ P Finset.Subset.rfl (fun _ hz _ hw => P.source hz hw)

end QGCT.Gap.PairTests
