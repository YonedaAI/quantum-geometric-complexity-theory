module

public import QGCT.Cycles.Separation

/-!
# Every exit of a failed check is zero or carries a distinct variable component
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Checks

variable {V Q : Type*}
variable {R : Rules α V Q} {b : V → Bool} {q r : Q} {v : V} {c e t : Bool}
  {x : Rail V Q} {d : Option V}

variable {K : Type*} [Field K]
variable {u w z : Data V Q K} {L : List Q}

def Marked (v : V) (u : Wire V Q → K) :=
  (∀ i, i≠v → u (.inl i)=0) ∧ (u (.inl v)=0 → ∀ i, u i=0)

theorem Marked.zero {y : Wire V Q → K} (hz : ∀ i, y i=0) : Marked v y :=
  ⟨fun i _ => hz (.inl i),fun _ => hz⟩

theorem Marked.scale {y y' : Wire V Q → K} (h : Marked v y)
    (he : ∃ c : K, ∀ i, y' i=c*y i) : Marked v y' := by
  obtain ⟨c,hc⟩ := he
  refine ⟨fun i hi => by rw [hc,h.1 i hi,mul_zero],fun hz i => ?_⟩
  rw [hc,mul_eq_zero] at hz
  rw [hc]
  exact mul_eq_zero.mpr (hz.imp_right fun h' => h.2 h' i)

def Blocked (q : Q) (u : Data V Q K) :=
  (∀ i, u (port q none true) i=0) ∧
    ∀ v, Marked v (u (port q (some v) true))

variable [Fintype V] [Fintype Q]

theorem tap_blocked (h : Mix S (tap R q c) u w) (hr : r≠q) (hu : Blocked r u) :
    Blocked r w := by
  refine ⟨fun i => ?_,fun v => (hu.2 v).scale (h.singleton _
    (fun _ he => tap_still (.inl hr) he))⟩
  apply h.vanish
  intro x he
  rw [tap_still (.inl hr) he]
  exact hu.1 i

theorem body_blocked (h : Evolves S (body R L) u w) (hr : r∉L) (hu : Blocked r u) :
    Blocked r w := by
  induction L generalizing u with
  | nil => exact (show u=w from h) ▸ hu
  | cons q L ih =>
    rw [List.mem_cons,not_or] at hr
    obtain ⟨z,hz,y,hy,h⟩ := h
    exact ih h hr.2 (tap_blocked hy hr.1 (tap_blocked hz hr.1 hu))

/-- An unsuccessful check has no free route. For each allowed variable
the outlet uses the same single branch that must carry that variable. -/
theorem failed_check (h : Mix S (tap R q true) u w)
    (hu : ∀ d i, u (port q d true) i=0) (hs : Separated u)
    (hb : Live b u) (hp : ¬ Pass R b q) : Blocked q w := by
  refine ⟨fun i => ?_,fun v => ?_⟩
  · apply h.vanish
    intro x he
    rw [tap_still (.inr (.inr (.inl rfl))) he]
    exact hu _ _
  cases he : R.accepts q v with
  | none =>
    apply Marked.zero
    intro i
    apply h.vanish
    intro x hx
    rw [tap_still (.inr (.inr (.inr ⟨v,rfl,he⟩))) hx]
    exact hu _ _
  | some e =>
    have hne : e≠b v := fun h' => hp ⟨v,he.trans (congrArg some h')⟩
    have h' : (!e)=b v := by
      revert hne
      cases e <;> cases b v <;> simp
    have hm : Marked v (u (branch v (!e))) :=
      ⟨hs v _,fun h0 => (hb v (h' ▸ h0)).elim⟩
    apply hm.scale
    apply h.isolate
    intro x hx hne'
    rcases tap_into_branch (hx.trans (tap_active he)) with rfl|⟨rfl,_⟩
    · exact (hne' rfl).elim
    exact hu _

theorem body_obstruction (h : Evolves S (body R L) u w)
    (hL : L.Nodup) (hu : ∀ q∈L, Ready q u) (hs : Separated u) (hb : Live b w) :
    Live b u ∧ ∀ q∈L, ¬ Pass R b q → Blocked q w := by
  induction L generalizing u with
  | nil =>
    rw [show u=w from h]
    exact ⟨hb,by simp⟩
  | cons q L ih =>
    obtain ⟨z,hz,y,hy,h⟩ := h
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hL
    have hq := hu q List.mem_cons_self
    have hf (d i) : z (port q d true) i=0 := by
      apply hz.vanish
      intro x he
      rw [tap_still (.inr (.inl (by decide))) he]
      exact hq.2 _ _
    have hq' : Quiet q true z := fun d v => hf d (.inl v)
    have hz' := tap_separated hz hq.1 hs
    have hy' (r) (hr : r∈L) : Ready r y := by
      have hr' : r≠q := fun e => hn (e ▸ hr)
      exact tap_ready hy hr' (tap_ready hz hr' (hu r (List.mem_cons_of_mem _ hr)))
    obtain ⟨hlive,hrest⟩ := ih h hl hy' (tap_separated hy hq' hz')
    have hzlive := tap_live hy hq' hlive
    refine ⟨tap_live hz hq.1 hzlive,fun r hr hp => ?_⟩
    rcases List.mem_cons.mp hr with rfl|hr
    · exact body_blocked h hn (failed_check hy hf hz' hzlive hp)
    exact hrest r hr hp

end Checks

end Switching

end QGCT.Cycles
