module

public import QGCT.Gap.GuardSavings

/-!
# A fresh coordinate exposes an arbitrary old pool

Assume that the negative promise contains a whole
copy of the old cube. Every nonconstant old output
is then recovered from its values on this promise.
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


variable {T' : Tests (r+1)} {p : Program signature (r+1) k}

/-- The old data use the tail coordinates. -/
def copies (U : Pool r) : Pool (r+1) := (fun w => w ∘ Fin.tail) '' U

def Moving (U : Pool r) : Prop := ∀ w ∈ U, ¬Static w

def Exposed (T : Tests (r+1)) : Prop := ∀ s, Xor.pin false s ∈ T.zeros

def address (r : ℕ) : Wire (r+1) := source 0

theorem address_live (r : ℕ) : ¬Static (address r) := primary_varies _

theorem address_exposed (r : ℕ) : Exposed (full (address r)) := by
  intro s
  change source 0 (Xor.pin false s) = false
  simp [source,Xor.pin]

theorem exposed_active (hz : Exposed T') (hu : Moving U) : Active T' (copies U) := by
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨a,ha⟩ := nonstatic_values (hu w hw) false
  obtain ⟨b,hb⟩ := nonstatic_values (hu w hw) true
  exact ⟨_,hz a,_,hz b,by simp [Xor.pin,ha,hb]⟩

theorem expose (hz : Exposed T') (hu : Moving U) (hp : Solves T' (copies U) p) :
    ∃ j, ∃ Q : Program signature r j, U ⊆ available interpretation Q ∧
      j + refund (Xor.pin false) p ≤ k ∧
      Q.cost bcost + refund (Xor.pin false) p ≤ p.cost bcost ∧
      Q.cost notCost ≤ p.cost notCost := by
  obtain ⟨j,Q,hQ,hb⟩ := restrict_program (Xor.pin_minor false) p
  refine ⟨j,Q,?_,hb⟩
  intro w hw
  obtain ⟨y,hy,he⟩ := hp.aux _ ⟨w,hw,rfl⟩
  have hh : y ∘ Xor.pin false = w := by
    funext s
    simpa [Xor.pin] using he (hz s)
  have hl : ¬Flat (Xor.pin false) y := by
    intro h
    exact hu w hw ⟨y (Xor.pin false (ground r)),hh.symm.trans (funext h)⟩
  exact hh ▸ (show y ∘ Xor.pin false ∈ available interpretation Q from hQ _ hy (Or.inl hl))

theorem copy_all {q : Program signature r k} (hq : U ⊆ available interpretation q) :
    ∃ p : Program signature (r+1) k, insert (address r) (copies U) ⊆ available interpretation p ∧
      ∀ w, p.cost w = q.cost w := by
  obtain ⟨p,hp,hc⟩ := Xor.project q
  refine ⟨p,Set.insert_subset ⟨.input 0,rfl⟩ ?_,hc⟩
  rintro _ ⟨w,hw,rfl⟩
  exact hp w (hq hw)

/-- Ordinary simultaneous outputs. The address and each added seven-bit
term use coordinates disjoint from the old data. -/
def disjoint (U : Pool r) (m : ℕ) : Pool (r+1+7*m) := attach (address r) (copies U) m

theorem disjoint_forward (m : ℕ) {q : Program signature r k}
    (hq : U ⊆ available interpretation q) :
    ∃ p : Program signature (r+1+7*m) (k+11*m), disjoint U m ⊆ available interpretation p ∧
      p.cost bcost = q.cost bcost + 11*m ∧ p.cost notCost = q.cost notCost := by
  obtain ⟨t,ht,hc⟩ := copy_all hq
  obtain ⟨p,hp,hb,hn⟩ := attach_forward m ht
  exact ⟨p,hp,by rw [hb,hc],by rw [hn,hc]⟩

theorem disjoint_tests (hu : Moving U) {q : Program signature (r+1+7*m) k}
    (hq : Solves (expand (full (address r)) m) (along (copies U) m) q) :
    ∃ j, ∃ p : Program signature r j, U ⊆ available interpretation p ∧
      j + 11*m ≤ k ∧ p.cost bcost + 11*m ≤ q.cost bcost ∧ p.cost notCost ≤ q.cost notCost := by
  have hz := address_exposed r
  obtain ⟨l,t,ht,hk,hb,hn⟩ := inverse (both_full (address_live r)) (exposed_active hz hu) hq
  obtain ⟨j,p,hp,hk',hb',hn'⟩ := expose hz hu ht
  exact ⟨j,p,hp,by omega,by omega,hn'.trans hn⟩

end QGCT.Gap.PairTests.Isolation.Guard
