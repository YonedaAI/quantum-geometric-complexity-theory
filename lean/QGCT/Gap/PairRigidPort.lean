module

public import QGCT.Gap.PairRigidMask
public import QGCT.Gap.PairUnrestricted

/-!
# Boolean restrictions forced by two exposed gates

A branch can be stopped either by a control on the inner
gate or by a control on its outer gate. A pair of such
controls erases dependence on the shared primary.
Conversely, an attainable controlling value of the
inner gate erases dependence on the private outer input.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {D : BitString n → Prop} {P : Scheme D} {H : Finset (Wire n)}
  {f d e : Wire n} {i j u a b v : Fin n} {α β γ δ : Bool}

def Mute (f : Wire n) (i a : Fin n) (α : Bool) (b : Fin n) (β : Bool) :=
  ∀ s t : BitString n, (∀ l, s l ≠ t l → l = i) →
    s a = α → t a = α → s b = β → t b = β → f s = f t

def Holds (z : Wire n) (i : Fin n) (α : Bool) :=
  ∀ s t : BitString n, s i = α → t i = α → z s = z t

theorem same {s t : BitString n} (hz : d ∈ P.gates) (h : ∀ x ∈ P.args d, x s = x t) : d s = d t := by
  obtain ⟨x,y,_,ha,hg⟩ := P.valid _ hz
  by_contra hn
  exact (hg.dep _ _ hn).elim (fun h' => h' (h x (by simp [ha])))
    (fun h' => h' (h y (by simp [ha])))

structure Port (P : Scheme D) (H : Finset (Wire n)) (i a u : Fin n)
    (d : Wire n) (α β : Bool) where
  arm : P.Arm H (source i) d
  peer : arm.peer = source a
  input : arm.port = source u
  first : Holds d a α
  second : Holds arm.outer u β

theorem port_exists (A : P.Arm H (source i) d) (ha : A.peer = source a)
    (hu : A.port = source u) : ∃ α β, Nonempty (Port P H i a u d α β) := by
  have hx : source a ∈ P.args d := by rw [A.args,ha]; simp
  have hy : source u ∈ P.args A.outer := hu ▸ A.inputEdge.edge
  obtain ⟨α,hα⟩ := stops (Net.mem_exterior.mp A.inner).1 hx
  obtain ⟨β,hβ⟩ := stops A.privateEdge.gate hy
  exact ⟨α,β,⟨⟨A,ha,hu,hα,hβ⟩⟩⟩

variable {s t : BitString n}

theorem Port.input_mem (A : Port P H i a u d α β) : source u ∈ H :=
  A.input ▸ A.arm.primary

theorem Port.peer_mem (A : Port P H i a u d α β) : source a ∈ H :=
  A.peer ▸ A.arm.peer_mem

theorem Port.blocked (A : Port P H i a u d α β) (B : Port P H i b v e γ δ)
    (ht : P.Trimmed f) (hf : f ∉ base n) (he : P.users (source i) = {d,e})
    (hd : ∀ l, s l ≠ t l → l = i)
    (ha : d s = d t ∨ A.arm.outer s = A.arm.outer t)
    (hb : e s = e t ∨ B.arm.outer s = B.arm.outer t) : f s = f t := by
  by_contra hn
  have he' := A.arm.path B.arm ht hf (mem_base.mpr ⟨_,rfl⟩) he (changes hd) hn
  rcases he' with h|h
  · exact ha.elim h.1 h.2
  exact hb.elim h.1 h.2

theorem Port.struck (A : Port P H i a u d α β) (B : Port P H i b v e γ δ)
    (ht : P.Trimmed f) (hf : f ∉ base n) (he : P.users (source i) = {d,e})
    (hi : source i ∈ P.forks) (hv : Stable f v) :
    ∃ s t, d s ≠ d t ∧ s a = !α ∧ t a = !α := by
  have hn : i ≠ v := fun h => B.arm.ordinary (by rw [B.input,← h]; exact hi)
  obtain ⟨s,t,hh,hd,hs,ht'⟩ := hv i hn δ
  have h : d s ≠ d t := fun h => hh
    (A.blocked B ht hf he hd (Or.inl h) (Or.inr (B.second s t hs ht')))
  have hk : s a = t a := by
    by_contra hy
    exact A.arm.different (A.peer.trans (congrArg source (hd a hy)))
  have hy : s a ≠ α := fun hy => h (A.first _ _ hy (hk.symm.trans hy))
  have opp : ∀ x y : Bool, x ≠ y → x = !y := by decide
  exact ⟨s,t,h,opp _ _ hy,hk.symm.trans (opp _ _ hy)⟩

theorem Port.masked_input (A : Port P H i a u d α β) (B : Port P H i b v e γ δ)
    (ht : P.Trimmed f) (hf : f ∉ base n) (he : P.users (source i) = {d,e})
    (hi : source i ∈ P.forks) (hv : Stable f v) :
    ∃ η, Mute f u i η a (!α) := by
  obtain ⟨s,t,h,hs,ht'⟩ := A.struck B ht hf he hi hv
  obtain ⟨b,hb⟩ := stops A.arm.privateEdge.gate A.arm.privateEdge.edge
  have hx : ∃ x, d x = b ∧ x a = !α := by
    have hy : d s = b ∨ d t = b := by revert h; cases d s <;> cases d t <;> cases b <;> simp
    exact hy.elim (fun hh => ⟨s,hh,hs⟩) (fun hh => ⟨t,hh,ht'⟩)
  obtain ⟨x,hx,hv⟩ := hx
  have hz (y : BitString n) (hy : y i = x i) (hu : y a = !α) : d y = b := by
    apply Eq.trans _ hx
    apply same (Net.mem_exterior.mp A.arm.inner).1
    intro z he
    rw [A.arm.args,A.peer,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact hy
    exact hu.trans hv.symm
  refine ⟨x i,?_⟩
  intro y z hd hy hz' hu hw
  have hg : P.Unique (source u) A.arm.outer := A.input ▸ A.arm.inputEdge
  have hc := (Net.Corridor.beginAt P (mem_base.mpr ⟨u,rfl⟩)).step hg
  by_contra hn
  exact hc.root ht (changes hd) hn (hb y z (hz y hy hu) (hz z hz' hw))

end QGCT.Gap.PairTests
