module

public import QGCT.Quantum.RidgeInterlock

/-!
# A comparator hides the other route on an entire test square
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x y z : BitString n} {g h q u v : Fin C.size} {b : Bool}
    {d e : ℕ} {f : Form (Wire n C.size)} {t : Fin C.size}

open scoped Classical

namespace Interlock

variable (a : D.Interlock k d i j v)

include a

lemma corner (px : π x) (hx : Fixed x D.z a.pins) (h : sig C v x = a.control)
    (ht : x j = !sig C a.source x) :
    sig C a.first x = a.control ∧ sig C a.low x = a.left ∧ sig C a.high x = a.right := by
  have h₁ := a.main.swap.equation px (screenPins_gate hx (mem_insert_self _ _))
  have h₂ := a.a.equation px (screenPins_gate hx (mem_insert_of_mem (mem_insert_self _ _)))
  have h₃ := a.b.equation px (screenPins_gate hx (by simp))
  rw [show traceAt C x (.gate v) = a.control from h,merge_forces] at h₁
  have e (b t : Bool) : operation b (!t) t = b := by cases b <;> cases t <;> rfl
  change sig C a.low x = operation _ (x j) (sig C a.source x) at h₂
  change sig C a.high x = operation _ (x j) (sig C a.source x) at h₃
  rw [ht,e] at h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

lemma choose_corner (b : Bool) (hx : Fixed x D.z a.pins)
    (hp : ∀ u, Varies x u {i,j} → π u) :
    ∃ y, Varies x y {i,j} ∧ y i = b ∧ y j = !sig C a.source y := by
  let z := Function.update x i b
  let y := Function.update z j (!sig C a.source z)
  have hz : Varies x z {i,j} := by
    intro t ht
    simp only [mem_insert,mem_singleton,not_or] at ht
    simp [z,ht.1]
  have hy : Varies x y {i,j} := by
    intro t ht
    simp only [mem_insert,mem_singleton,not_or] at ht
    simp [y,z,ht.1,ht.2]
  have he : Varies z y {j} := by
    intro t ht
    simp [y,notMem_singleton.mp ht]
  have e := a.constant (hp _ hz) (hp _ hy) he (screenPins_move hx a.active hz)
  exact ⟨_,hy,by simp [y,z,a.ne],by rw [← e];simp [y]⟩

/-- If the output is i on the whole test square, the earlier gate v must
take the value neutral for its first reader. No shape or monotonicity
assumption is made on the screened interior. -/
theorem reveal (hx : Fixed x D.z a.pins)
    (hp : ∀ u, Varies x u {i,j} → π u ∧ sig C D.out u = u i) :
    sig C v x = !a.control := by
  by_contra hn
  have he : sig C v x = a.control := by
    cases hu : sig C v x <;> cases ht : a.control <;> simp [hu,ht] at hn ⊢
  have hp' := fun u h => (hp u h).1
  obtain ⟨y,hy,hy',hy''⟩ := a.choose_corner false hx hp'
  obtain ⟨z,hz,hz',hz''⟩ := a.choose_corner true hx hp'
  have h₀ : π x := hp' _ (fun _ _ => rfl)
  obtain ⟨py,f⟩ := hp _ hy
  obtain ⟨pz,g⟩ := hp _ hz
  have hyv := a.still h₀ py hy hx
  have hzv := a.still h₀ pz hz hx
  have hcy := screenPins_move hx a.active hy
  have hcz := screenPins_move hx a.active hz
  obtain ⟨f₁,f₂,f₃⟩ := a.corner py hcy (hyv.symm.trans he) hy''
  obtain ⟨g₁,g₂,g₃⟩ := a.corner pz hcz (hzv.symm.trans he) hz''
  have h : sig C D.out y = sig C D.out z := by
    refine screened a.active a.enters a.closed py pz
      (fun _ h => (hy _ h).symm.trans (hz _ h)) hcy ?_ D.keep a.out
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl
    · exact f₁.trans g₁.symm
    · exact f₂.trans g₂.symm
    exact f₃.trans g₃.symm
  rw [f,g,hy',hz'] at h
  contradiction

end Interlock

end QGCT.Quantum.Residual.Frame
