module

public import QGCT.Quantum.PulseLayer

/-!
# A directed shell separates the paired data
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Pulse

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo

variable {n r s t h : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g : Fin C.size} {w : Wire n C.size} {x y : BitString n}
    {A B : Finset (Fin n)}

open scoped Classical

variable {J : Type} [Fintype J] {f : BooleanFunction n} {T : Test f J}
    {S : Finset J} {a b : J → Bool}

lemma port_near {u : Site C} (hu : u ∈ ports C g)
    (p : Near C A t (source C u)) : Near C A (t+1) (.gate g) := by
  rcases mem_insert.mp hu with rfl|h
  · exact p.mono (Nat.le_succ _)
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact Near.step (g:=g) (j:=j) p

lemma joint_gate {u v : Site C} (h : v ∈ (venue C).near u) (e : source C u ≠ source C v) :
    ∃ g, u ∈ ports C g ∧ v ∈ ports C g := by
  change v ∈ linked C u at h
  simp only [linked,mem_insert] at h
  rcases h with rfl|rfl|rfl|h
  · exact (e rfl).elim
  · exact (e (ahead_same _).symm).elim
  · exact (e (behind_same _).symm).elim
  obtain ⟨g,hv,hu⟩ := group_iff.mp h
  exact ⟨g,hu,hv⟩

/-- No dependencies on data outside the two designated entries. -/
def Paired (T : Test f J) :=
  (∀ i j, T.left i ≠ T.right j) ∧
  ∀ a b : J → Bool, ∀ k, T.row a k ≠ T.row b k →
    ∃ i, a i ≠ b i ∧ (T.left i = k ∨ T.right i = k)

def Split (C : Circuit signature n 1) (T : Test f J) (r : ℕ) (S : Finset J) :=
  Separate C (S.image T.left) (S.image T.right) r

def shell (C : Circuit signature n 1) (T : Test f J) (S : Finset J) (t : ℕ) :=
  layer C (S.image T.left ∪ S.image T.right) t

omit [Fintype J] in
theorem Split.recover (p : Split C T r S) (ht : t < r)
    (hc : C.Computes interpretation (single f)) (hp : Paired T)
    (hs : ∀ i ∉ S, a i = b i) (he : ∀ g ∈ shell C T S t, T.signal C g a = T.signal C g b) :
    a = b := by
  let X := S.image T.left
  let Y := S.image T.right
  have hm (k) (hk : T.row a k ≠ T.row b k) : k ∈ X ∪ Y := by
    obtain ⟨i,hi,h⟩ := hp.2 a b k hk
    have h' : i ∈ S := by_contra fun e => hi (hs _ e)
    rcases h with rfl|rfl
    · exact mem_union_left _ (mem_image_of_mem _ h')
    exact mem_union_right _ (mem_image_of_mem _ h')
  funext i
  by_contra hn
  have hi : i ∈ S := by_contra fun e => hn (hs _ e)
  let D := univ.filter fun v : Site C => Near C X t (source C v)
  have hl : raw C (T.left i) ∈ D :=
    mem_filter.mpr ⟨mem_univ _,near_input.mpr (mem_image_of_mem _ hi)⟩
  have hr : raw C (T.right i) ∉ D := by
    intro h
    obtain ⟨j,_,he⟩ := mem_image.mp (near_input.mp (mem_filter.mp h).2)
    exact hp.1 _ _ he
  obtain ⟨u,hu,v,hv,hv',_,h₂⟩ := T.crossing C hc a b i hn D hl hr
  have hx := (mem_filter.mp hu).2
  have hy : ¬Near C X t (source C v) := fun h => hv' (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hn' : source C u ≠ source C v := fun h => hy (h ▸ hx)
  obtain ⟨g,hg,hg'⟩ := joint_gate hv hn'
  have hz := (near_union.mp (confined (C:=C) (t:=t) hm he _ h₂)).resolve_left hy
  exact p g ((port_near hg hx).mono ht) ((port_near hg' hz).mono ht)

end QGCT.Quantum.Pulse
