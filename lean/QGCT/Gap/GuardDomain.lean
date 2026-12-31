module

public import QGCT.Gap.PromiseBalanced

/-!
# Keeping auxiliary outputs on the old negative rows

The alarm construction preserves every raw polarity of
each signal varying on the old negative rows. Additional
gates outside the output cone can be simulated there,
using at most the original binary and inversion budgets.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open Certificate ExactOr
open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z u v w : Wire n}
  {A : Book n} {G : Finset (Wire n)} {ρ σ : Slice n r}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {hg : g (ground r) = false}
  {R : BitString r → Prop} {a b : BitString r} {p q : Row} {i j l : Vertex}

variable {Q : Program signature r m} {Q' : Program signature r k}
  {W : Finset (Wire r)} {d c : ℕ} {F : Bool → Bool → Bool}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost


def flag (ρ : Slice n r) : Wire r := fun s => decide (¬ ρ.dark s)

@[simp] theorem quiet_flag {s : BitString r} : DetectorsQuiet {flag ρ} s ↔ ρ.dark s := by
  simp [flag,DetectorsQuiet,ρ.zero]

theorem live_tag (A : Book n) : ρ.Live (A.tag x) ↔ ρ.Live x := by
  simp [Slice.Live,Slice.Cold,Book.tag]

def Holds (ρ : Slice n r) (A : Book n) (b : BitString r) (Q : Program signature r m)
    (G : Finset (Wire n)) :=
  ∀ x ∈ G, ρ.Live x → ExactOr.Supplies ρ A b Q {flag ρ} x

theorem Holds.mono (h : Holds ρ A b Q G)
    (hq : available interpretation Q ⊆ available interpretation Q') :
    Holds ρ A b Q' G :=
  fun _ hx hl => (h _ hx hl).mono hq Finset.Subset.rfl

theorem begin_hold (h : Watch P A ρ b Q W P.gates) : Holds ρ A b Q P.all := by
  intro x hx hl u hu he
  obtain ⟨v,hv,hw⟩ := h.active _ hx (fun hh => hl hh.cold) _ hu he
  exact ⟨_,hv,fun s hs => hw _ (h.safe s (quiet_flag.mp hs))⟩

theorem live_child (hF : F = Bool.and ∨ F = Bool.or)
    (hx : A.tag u = x) (hy : A.tag v = y) (he : A.tag (entry F u v) = z)
    (hz : ρ.Live z) (hc : ρ.Cold x) :
    ρ.Live y ∧ ∀ s, ρ.dark s → entry F u v (ρ.map s) = v (ρ.map s) := by
  have hn : ¬Controls ρ x z := fun h => hz (fun s hs => h _ (hc _ hs))
  have hh (s) (hs : ρ.dark s) : entry F u v (ρ.map s) = v (ρ.map s) := by
    have hu := hc s hs
    rw [← hx] at hu
    have hw : u (ρ.map s) = u (ref ρ) := by simpa [Book.tag,ref] using hu
    rw [entry,hw,neutral hF hx he hn]
  refine ⟨?_,hh⟩
  rw [← he,live_tag] at hz
  rw [← hy,live_tag]
  exact fun hl => hz (fun s hs => (hh s hs).trans ((hl s hs).trans (hh _ ρ.zero).symm))

theorem Holds.pass (h : Holds ρ A b Q G)
    (hF : F = Bool.and ∨ F = Bool.or) (hv : v ∈ A) (hx : A.tag u = x)
    (hy : A.tag v = y) (he : A.tag (entry F u v) = z) (hb : y ∈ G)
    (hz : ρ.Live z) (hc : ρ.Cold x) :
    Models ρ b Q {flag ρ} (entry F u v) := by
  obtain ⟨hl,hh⟩ := live_child hF hx hy he hz hc
  obtain ⟨w,hw,hh'⟩ := h y hb hl v hv hy
  exact ⟨w,hw,fun s hs => (hh' s hs).trans (hh s (quiet_flag.mp hs)).symm⟩

theorem Holds.compute (h : Holds ρ A b Q G)
    (ha : x ∈ G) (hb : y ∈ G) (hl : ρ.Live z) (hm : ExactOr.Physical A z x y) :
    ∃ j, ∃ V : Program signature r j, available interpretation Q ⊆ available interpretation V ∧
      ExactOr.Supplies ρ A b V {flag ρ} z ∧ j + Q.cost bcost ≤ m + V.cost bcost + A.due ρ z ∧
      V.cost bcost ≤ Q.cost bcost + 1 := by
  obtain ⟨F,hF,u,hu,v,hv,hx,hy,hw,hz⟩ := hm
  have hh : ∃ j, ∃ V : Program signature r j, available interpretation Q ⊆ available interpretation V ∧
      Models ρ b V {flag ρ} (entry F u v) ∧ j + Q.cost bcost ≤ m + V.cost bcost ∧
      V.cost bcost ≤ Q.cost bcost + 1 := by
    by_cases h₁ : ρ.Cold x
    · exact ⟨_,Q,Set.Subset.rfl,h.pass hF hv hx hy hz hb hl h₁,le_rfl,by omega⟩
    by_cases h₂ : ρ.Cold y
    · have he : entry F u v = entry F v u := by
        funext s
        rcases hF with rfl|rfl
        · exact Bool.and_comm _ _
        exact Bool.or_comm _ _
      rw [he] at hz ⊢
      exact ⟨_,Q,Set.Subset.rfl,h.pass hF hu hy hx hz ha hl h₂,le_rfl,by omega⟩
    obtain ⟨s,hs,hs'⟩ := h x ha h₁ u hu hx
    obtain ⟨t,ht,ht'⟩ := h y hb h₂ v hv hy
    obtain ⟨V,hV,hc,he⟩ := Stock.binary hF hs ht
    exact ⟨_,V,hV,⟨_,hc,fun a hh => by simp [entry,hs' a hh,ht' a hh]⟩,by omega,by omega⟩
  obtain ⟨j,V,hV,hc,he,hd⟩ := hh
  obtain ⟨l,T,hT,hr,hu,hb⟩ := supply hc hw
  rw [hz] at hr hu
  exact ⟨l,T,hV.trans hT,hr.full (fun h => hl h.2),by omega,by omega⟩

theorem Holds.step (h : Holds ρ A b Q G) (hs : Actual P A)
    (hz : z ∈ P.gates) (hp : ∀ x ∈ P.args z, x ∈ G) :
    ∃ j, ∃ V : Program signature r j, available interpretation Q ⊆ available interpretation V ∧
      Holds ρ A b V (insert z G) ∧ j + Q.cost bcost ≤ m + V.cost bcost + A.due ρ z ∧
      V.cost bcost ≤ Q.cost bcost + 1 := by
  by_cases hl : ρ.Live z
  · obtain ⟨x,y,_,he,hm⟩ := hs z hz
    obtain ⟨j,V,hV,hc,hd⟩ := h.compute (hp x (by simp [he])) (hp y (by simp [he])) hl hm
    refine ⟨j,V,hV,?_,hd⟩
    intro u hu hh
    rcases mem_insert.mp hu with rfl|hu
    · exact hc
    exact h.mono hV _ hu hh
  refine ⟨_,Q,Set.Subset.rfl,?_,by omega,by omega⟩
  intro u hu hh
  rcases mem_insert.mp hu with rfl|hu
  · exact (hl hh).elim
  exact h _ hu hh

end QGCT.Gap.PairTests.Isolation.Guard
