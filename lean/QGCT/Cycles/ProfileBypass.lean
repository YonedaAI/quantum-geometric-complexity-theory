module

public import QGCT.Cycles.ProfileRoutes

/-!
# A common auxiliary track cannot carry independent pure signals for free

At the baseline the distinguished auxiliary coordinate must survive
until the end. Every bypass output then either vanishes or carries a
nonzero component of that same coordinate.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Profiles

open Marking
variable {I K : Type*}

abbrev Data (I K : Type*) := Track I → Option I → K
variable [Field K] {u v w : Data I K} {j : I} {c : Bool} {x : Track I}

def Scales (u v : Data I K) (x : Track I) := ∃ d : K, ∀ i, v x i=d*u x i
def Protected (u : Data I K) (x : Track I) := u x none=0 → ∀ k, u x k=0

theorem Scales.trans (h : Scales u v x) (h' : Scales v w x) : Scales u w x := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := h'
  exact ⟨d*c,fun i => by rw [hd,hc,mul_assoc]⟩

theorem Scales.zero (h : Scales u v x) {i : Option I} (hz : u x i=0) : v x i=0 := by
  obtain ⟨d,hd⟩ := h
  rw [hd,hz,mul_zero]

theorem Scales.protect (h : Scales u v x) (hp : Protected u x) : Protected v x := by
  obtain ⟨d,hd⟩ := h
  intro hz k
  rw [hd] at hz ⊢
  rcases mul_eq_zero.mp hz with he|he
  · rw [he,zero_mul]
  rw [hp he k,mul_zero]

variable [Fintype I]

theorem untouched (h : Mix S (touch j c) u v) (hx : x≠none) (hp : x≠port j c) :
    Scales u v x := by
  apply h.singleton
  intro y he
  have hi := congrArg Prod.fst he
  simp only [Stage.tag,touch,ite_eq_right hp] at hi
  split at hi
  · exact (hx hi.symm).elim
  exact hi

omit [Fintype I] in
theorem touch_only {z : Track I} (he : (touch j c).tag S z=(touch j c).tag S none) :
    z=none ∨ z=port j c := by
  have hi := congrArg Prod.fst he
  simp only [Stage.tag,touch,ite_self] at hi
  by_cases hz : z=port j c
  · exact .inr hz
  exact .inl (by simpa [hz] using hi)

theorem touch_live (h : Mix S (touch j c) u v) (hf : u (port j c) none=0)
    (hv : v none none≠0) : u none none≠0 := by
  intro hz
  apply hv
  apply h.vanish
  intro z he
  rcases touch_only he with rfl|rfl
  · exact hz
  exact hf

theorem touch_protect (h : Mix S (touch j true) u v) (hf : ∀ i, u (stop j) i=0)
    (hu : u none none≠0) : Protected v (stop j) := by
  have hy : (touch j true).tag S (stop j)=(touch j true).tag S none := by
    simp [Stage.tag,touch,port,stop]
  obtain ⟨a,ha⟩ := h.isolate (stop j) none fun z he hz => by
    have he' := (touch_only (he.trans hy)).resolve_left hz
    rw [he']
    exact hf
  intro hz i
  rw [ha] at hz ⊢
  rw [(mul_eq_zero.mp hz).resolve_right hu,zero_mul]

def Fresh (u : Data I K) (L : List I) :=
  ∀ i∈L, u (start i) none=0 ∧ ∀ k, u (stop i) k=0

def Guarded (u : Data I K) := ∀ i, Protected u (stop i)

variable {L : List I}

theorem bypass_live (h : Evolves S (bypass L) u w) (hn : L.Nodup)
    (hf : Fresh u L) (hw : w none none≠0) :
    u none none≠0 ∧ (Guarded u → Guarded w) ∧ ∀ i, Scales u w (mid i) := by
  induction L generalizing u with
  | nil =>
    have he : u=w := h
    subst w
    exact ⟨hw,id,fun i => ⟨1,fun _ => by simp⟩⟩
  | cons j L ih =>
    obtain ⟨v,h₁,t,h₂,ht⟩ : ∃ v, Mix S (touch j false) u v ∧
        ∃ t, Mix S (touch j true) v t ∧ Evolves S (bypass L) t w := h
    have hj := (List.nodup_cons.mp hn).1
    have hstop (i : I) : Scales u v (stop i) :=
      untouched h₁ (by simp [stop]) (by simp [stop,port,start])
    have hv (k) : v (stop j) k=0 := (hstop j).zero ((hf j (by simp)).2 k)
    have hkeep (i : I) (hi : i≠j) : Scales u t (stop i) :=
      (hstop i).trans (untouched h₂ (by simp [stop]) (by simp [port,stop,hi]))
    have hmid (i : I) : Scales u t (mid i) :=
      (untouched h₁ (by simp [mid]) (by simp [mid,port,start])).trans
        (untouched h₂ (by simp [mid]) (by simp [mid,port,stop]))
    have hf' : Fresh t L := by
      intro i hi
      have he : i≠j := by rintro rfl; contradiction
      have hs : Scales u t (start i) :=
        (untouched h₁ (by simp [start]) (by simp [start,port,he])).trans
          (untouched h₂ (by simp [start]) (by simp [start,port,stop]))
      obtain ⟨h₃,h₄⟩ := hf i (List.mem_cons_of_mem j hi)
      exact ⟨hs.zero h₃,fun k => (hkeep i he).zero (h₄ k)⟩
    obtain ⟨hu,hg'',hm⟩ := ih ht (List.nodup_cons.mp hn).2 hf'
    have hvl := touch_live h₂ (hv none) hu
    refine ⟨touch_live h₁ (hf j (by simp)).1 hvl,?_,fun i => (hmid i).trans (hm i)⟩
    intro hg
    have hg' : Guarded t := by
      intro i
      by_cases he : i=j
      · subst i
        exact touch_protect h₂ hv hvl
      exact (hkeep i he).protect (hg i)
    exact hg'' hg'

end Profiles

end Switching

end QGCT.Cycles
