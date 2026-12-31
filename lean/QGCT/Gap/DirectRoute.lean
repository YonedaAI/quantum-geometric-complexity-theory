module

public import QGCT.Gap.PairRigidStrict

/-!
# The first repeated wire of each primary

Before a shared use, a changing input has fixed orientation
whenever it matters. Any other fork at the same or a lower
rank is independent of this input.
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

def Along (i : Fin n) (s t : BitString n) := ∀ u, s u ≠ t u → u = i

inductive Trail (P : Scheme D) (i : Fin n) : Wire n → Prop
  | start : Trail P i (source i)
  | next {x y : Wire n} : Trail P i x → P.Unique x y → Trail P i y

theorem Trail.path (h : Trail P i x) : ∃ c : P.Corridor (source i) x, Disjoint c.before P.forks := by
  induction h with
  | start => exact ⟨Net.Corridor.beginAt P (mem_base.mpr ⟨_,rfl⟩),by simp [Net.Corridor.beginAt]⟩
  | @next x y h e ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c.step e,disjoint_left.mpr ?_⟩
    intro w hw hf
    rcases mem_insert.mp hw with rfl|hw
    · have hd : P.degree w ≤ 1 := card_le_one.mpr fun a ha b hb =>
        (e.only a (Net.mem_users.mp ha).1 (Net.mem_users.mp ha).2).trans
          (e.only b (Net.mem_users.mp hb).1 (Net.mem_users.mp hb).2).symm
      have hu := (Net.mem_forks.mp hf).2
      omega
    exact disjoint_left.mp hc hw hf

theorem Trail.root (h : Trail P i x) (ht : P.Trimmed f) (hs : Along i s t)
    (hf : f s ≠ f t) : x s ≠ x t := by
  obtain ⟨c,_⟩ := h.path
  exact c.root ht (changes hs) hf

theorem Trail.inherited (h : Trail P i x) (e : P.Unique x y) (hs : Along i s t)
    (hy : y s ≠ y t) : x s ≠ x t := by
  obtain ⟨c,_⟩ := h.path
  have ho := changes (P:=P) hs
  obtain ⟨v,hv,he⟩ := ho.gate _ e.gate hy
  have hu : v = x := by_contra fun hn => c.sibling e hv hn ho he
  exact hu ▸ he

theorem other_value {a b c : Bool} (h : a ≠ b) (hc : a ≠ c) : b = c := by
  revert h hc
  cases a <;> cases b <;> cases c <;> simp

theorem Trail.orient (h : Trail P i x) (hs : Along i s t) (ha : Along i a b)
    (hu : x s ≠ x t) (hv : x a ≠ x b) (he : s i = a i) : x s = x a := by
  induction h with
  | start => exact he
  | @next x y h e ih =>
    have ht := h.inherited e hs hu
    have hb := h.inherited e ha hv
    have hh := ih ht hb
    obtain ⟨β,hβ⟩ := stops e.gate e.edge
    by_cases hn : x s = β
    · exact hβ _ _ hn (hh.symm.trans hn)
    have hl := hβ _ _ (other_value ht hn) (other_value hb (fun he => hn (hh.trans he)))
    exact other_value hu.symm (hl.symm ▸ hv.symm : y t ≠ y a)

theorem Trail.ignores (h : Trail P i x) (hy : y ∈ P.forks) (hn : y ≠ x)
    (hl : P.rank y ≤ P.rank x) (hs : Along i s t) : y s = y t := by
  obtain ⟨c,hc⟩ := h.path
  by_contra he
  have ho := changes (P:=P) hs
  have hw := (Net.mem_forks.mp hy).1
  have hb : y ∉ c.before := fun h => disjoint_left.mp hc h hy
  rcases P.mem_all.mp hw with hi|hg
  · exact hn ((mem_insert.mp (show y ∈ insert x c.before by
      rw [ho.input _ hi he]; exact c.start)).resolve_right hb)
  obtain ⟨w,hg',hv⟩ := ho.gate _ hg he
  have hp : w ∉ c.before := fun h => hb ((c.exit _ h y hg hg').resolve_left hn)
  exact (P.lower hg hg').not_ge (hl.trans (c.forces ho (P.source hg hg') hv hp).2)

structure Carriers (P : Scheme D) (f : Wire n) where
  node : Fin n → Wire n
  path : ∀ i, Trail P i (node i)
  endAt : ∀ i, node i ∈ P.forks ∨ node i = f

theorem carriers (ht : P.Used f) : Nonempty (Carriers P f) := by
  have hh (i : Fin n) : ∃ x, Trail P i x ∧ (x ∈ P.forks ∨ x = f) := by
    let T := P.all.filter (Trail P i)
    obtain ⟨x,hx,hm⟩ := T.exists_max_image P.rank
      ⟨_,mem_filter.mpr ⟨P.inp (mem_base.mpr ⟨i,rfl⟩),Trail.start⟩⟩
    obtain ⟨hw,hc⟩ := mem_filter.mp hx
    refine ⟨x,hc,?_⟩
    by_contra! hn
    obtain ⟨y,hy⟩ := ht.parent hw hn.2
    have e := Net.unique_of_not_fork hy hn.1
    exact (P.lower e.gate e.edge).not_ge
      (hm y (mem_filter.mpr ⟨P.node e.gate,hc.next e⟩))
  choose τ hτ h using hh
  exact ⟨⟨τ,hτ,h⟩⟩

end QGCT.Gap.PairTests
