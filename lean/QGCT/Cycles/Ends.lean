module

public import QGCT.Cycles.Bottleneck

/-!
# Initial and terminal conditions force a consistent gate assignment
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

variable {K : Type*} [Field K] [Fintype V] [Fintype Q]
variable {u w z : Data V Q K} {L : List Q}

def seed (x : Rail V Q) (i : Wire V Q) : K := if x=entry i then 1 else 0

def Pure (u : Data V Q K) :=
  ∀ i, u (exit i) i≠0 ∧ ∀ j, j≠i → u (exit i) j=0

omit [Fintype V] [Fintype Q] in
theorem pure_of_rescale (h : ∀ i, ∃ c : K, ∀ j, seed (entry i) j=c*u (exit i) j) :
    Pure u := by
  intro i
  obtain ⟨a,ha⟩ := h i
  have hs := ha i
  simp only [seed,ite_true] at hs
  have hn : a*u (exit i) i ≠ 0 := by rw [← hs]; exact one_ne_zero
  refine ⟨(mul_ne_zero_iff.mp hn).2,fun j hj => ?_⟩
  have he := ha j
  have hh : entry i≠entry j := (state_injective _ _ _).ne hj.symm
  rw [seed,ite_eq_right hh] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero_iff.mp hn).1

theorem fork_separated (h : Mix S (junction R false) seed u) : Separated u := by
  intro v t i hi
  apply h.vanish
  intro x he
  obtain ⟨e,rfl⟩ := junction_into_branch he
  simp [seed,entry,state,hi.symm]

theorem fork_ready (h : Mix S (junction R false) seed u) (q : Q) :
    Ready q u := by
  constructor
  · intro d i
    apply h.vanish
    intro x he
    obtain ⟨e,rfl,_⟩ := junction_into_port he
    simp [seed,entry,state]
  intro d i
  apply h.vanish
  intro x he
  obtain ⟨e,rfl,_⟩ := junction_into_port he
  cases i <;> simp [seed,entry,state]

theorem fork_allowed (h : Mix S (junction R false) seed u) (hb : Live b u) :
    Allowed R S b := by
  intro v hvt
  apply junction_guard.mp
  by_contra hn
  apply hb v
  rw [hvt]
  apply h.vanish
  intro x he
  have h' : x≠entry (.inl v) := fun hx => hn (by rw [hx] at he; exact he)
  exact ite_eq_right h'

theorem merge_live (h : Mix S (junction R true) u w) (hp : Pure w) :
    ∃ b, Live b u := by
  have hv (v : V) : ∃ t, u (branch v t) (.inl v)≠0 := by
    by_contra! hn
    apply (hp (.inl v)).1
    apply h.vanish
    intro x he
    obtain ⟨e,rfl⟩ := junction_into_branch (v:=v) (e:=false) he
    exact hn e
  choose b hb using hv
  exact ⟨b,hb⟩

theorem merge_blocked (h : Mix S (junction R true) u w) (hp : Pure w) :
    ¬ Blocked q u := by
  intro hb
  obtain ⟨a,ha,he⟩ := h (port q none true)
  have hh (x) (hx : a x≠0) : ∃ d, x=port q d true := by
    obtain ⟨d,hd,_⟩ := junction_into_port (ha x hx)
    exact ⟨d,hd⟩
  have hv (v : V) :
      a (port q (some v) true)*u (port q (some v) true) (.inl v)=0 := by
    have hz := (hp (.inr q)).2 (.inl v) (by simp)
    change w (port q none true) (.inl v)=0 at hz
    rw [he,sum_eq_single_of_mem (port q (some v) true) (mem_univ _)] at hz
    · exact hz
    intro x _ hx
    by_cases ha' : a x=0
    · rw [ha',zero_mul]
    obtain ⟨d,rfl⟩ := hh x ha'
    cases d with
    | none => rw [hb.1,mul_zero]
    | some i =>
      have hn : v≠i := fun e => hx (by rw [e])
      rw [(hb.2 i).1 v hn,mul_zero]
  apply (hp (.inr q)).1
  change w (port q none true) (.inr q)=0
  rw [he]
  apply sum_eq_zero
  intro x _
  by_cases ha' : a x=0
  · rw [ha',zero_mul]
  obtain ⟨d,rfl⟩ := hh x ha'
  cases d with
  | none => rw [hb.1,mul_zero]
  | some i =>
    rw [(hb.2 i).2 ((mul_eq_zero.mp (hv i)).resolve_left ha'),mul_zero]

theorem feasible_of_pure (h : Evolves S (stages R L) seed w)
    (hL : L.Nodup) (hc : ∀ q, q∈L) (hp : Pure w) : Feasible R S := by
  rw [stages,Evolves.append] at h
  obtain ⟨z,hz,hw⟩ := h
  rw [Evolves.single] at hw
  rw [Evolves.append] at hz
  obtain ⟨u,hu,hz⟩ := hz
  rw [Evolves.single] at hu
  obtain ⟨b,hb⟩ := merge_live hw hp
  obtain ⟨hb',hk⟩ := body_obstruction hz hL (fun q _ => fork_ready hu q) (fork_separated hu) hb
  refine ⟨b,fork_allowed hu hb',fun q => ?_⟩
  exact of_not_not fun hn => merge_blocked hw hp (hk q (hc q) hn)

end Checks

end Switching

end QGCT.Cycles
