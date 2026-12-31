module

public import QGCT.Gap.ExactOrStock

/-!
# Monitoring positive and signed alarms together

Positive alarms require only OR gates at readout. Signed
alarms can use any polarity and may need one NOT at the end.
Independent budgets track binary gates and inversion tokens.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.ExactOr

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open Certificate
open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z u v w : Wire n}
  {A : Book n} {G : Finset (Wire n)} {ρ σ : Slice n r}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {hg : g (ground r) = false}
  {R : BitString r → Prop} {a b : BitString r} {p q : Row} {i j l : Vertex}

variable {Q : Program signature r m} {Q' : Program signature r k}
  {W : Finset (Wire r)} {d c : ℕ} {F : Bool → Bool → Bool}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

structure Watch (P : Scheme D) (A : Book n) (ρ : Slice n r)
    (b : BitString r) (Q : Program signature r m) (W : Finset (Wire r))
    (G : Finset (Wire n)) : Prop where
  stock : ∀ w ∈ W, Stock b Q w
  low : ∀ w ∈ W, A.Allows (w (ground r))
  safe : ∀ s, ρ.dark s → DetectorsQuiet W s
  calm : ∀ x ∈ base n ∪ G, Good P A ρ x → ∀ s, DetectorsQuiet W s →
    x (ρ.map s) = x (ref ρ)
  active : ∀ x ∈ base n ∪ G, ¬ Good P A ρ x → Supplies ρ A b Q W x

def Budget (P : Scheme D) (A : Book n) (ρ : Slice n r)
    (b : BitString r) (G : Finset (Wire n)) (c d : ℕ) :=
  ∃ m, ∃ Q : Program signature r m, ∃ W, Watch P A ρ b Q W G ∧
    m ≤ Q.cost bcost + c ∧ Q.cost bcost + W.card ≤ d

theorem Watch.extend (h : Watch P A ρ b Q W G)
    (hq : available interpretation Q ⊆ available interpretation Q')
    (hz : ¬ Good P A ρ z) (hs : Supplies ρ A b Q' W z) :
    Watch P A ρ b Q' W (insert z G) := by
  refine ⟨fun w hw => (h.stock _ hw).mono hq,h.low,h.safe,?_,?_⟩
  · intro x hx
    rw [union_insert,mem_insert] at hx
    rcases hx with rfl|hx
    · exact fun hh => (hz hh).elim
    exact h.calm _ hx
  intro x hx
  rw [union_insert,mem_insert] at hx
  rcases hx with rfl|hx
  · exact fun _ => hs
  exact fun hh => (h.active _ hx hh).mono hq Finset.Subset.rfl

theorem Watch.skip (h : Watch P A ρ b Q W G) (hz : Good P A ρ z)
    (hs : ∀ s, DetectorsQuiet W s → z (ρ.map s) = z (ref ρ)) :
    Watch P A ρ b Q W (insert z G) := by
  refine ⟨h.stock,h.low,h.safe,?_,?_⟩
  · intro x hx
    rw [union_insert,mem_insert] at hx
    rcases hx with rfl|hx
    · exact fun _ => hs
    exact h.calm _ hx
  intro x hx
  rw [union_insert,mem_insert] at hx
  rcases hx with rfl|hx
  · exact fun hh => (hh hz).elim
  exact h.active _ hx

theorem Watch.emit (h : Watch P A ρ b Q W G)
    (hq : available interpretation Q ⊆ available interpretation Q')
    (hz : Good P A ρ z) (hl : HasLow ρ A z) (hs : Ready ρ A b Q' W z) :
    ∃ V, Watch P A ρ b Q' V (insert z G) ∧ V.card ≤ W.card + 1 := by
  obtain ⟨u,he,hc,v,hv,hw⟩ := hs.signal hl
  have hf : A.Allows (v (ground r)) := by rw [hw _ (quiet_zero W)]; exact hc
  have hq' (s : BitString r) (hs : DetectorsQuiet (insert v W) s) : DetectorsQuiet W s :=
    fun _ hw => hs _ (mem_insert_of_mem hw)
  refine ⟨insert v W,⟨?_,?_,?_,?_,?_⟩,card_insert_le _ _⟩
  · intro w hh
    rcases mem_insert.mp hh with rfl|hh
    · exact hv
    exact (h.stock _ hh).mono hq
  · intro w hh
    rcases mem_insert.mp hh with rfl|hh
    · exact hf
    exact h.low _ hh
  · intro s hh w ha
    rcases mem_insert.mp ha with rfl|ha
    · rw [hw s (h.safe s hh),hw _ (quiet_zero W)]
      have hu := hz.cold s hh
      rw [← he] at hu
      simpa [Book.tag] using hu
    exact h.safe _ hh w ha
  · intro x hx ha s hh
    rw [union_insert,mem_insert] at hx
    rcases hx with rfl|hx
    · have hu := (hw s (hq' _ hh)).symm.trans
        ((hh v (mem_insert_self _ _)).trans (hw _ (quiet_zero W)))
      rw [← he]
      simp [Book.tag,hu,ref]
    exact h.calm x hx ha s (hq' _ hh)
  intro x hx
  rw [union_insert,mem_insert] at hx
  rcases hx with rfl|hx
  · exact fun hh => (hh hz).elim
  exact fun hh => (h.active _ hx hh).mono hq (subset_insert _ _)

def silent (P : Scheme D) (A : Book n) (ρ : Slice n r) (z : Wire n) :=
  blocked P A ρ z ∨ ∀ x ∈ P.args z, Good P A ρ x

theorem silent.good (h : silent P A ρ z) (hz : z ∈ P.gates) : Good P A ρ z := by
  rcases h with (hh|⟨_,hx,hs,hc⟩)|hh
  · exact .flat hh
  · exact .fixed hz hx hs hc
  exact .both hz hh

theorem Watch.silent (h : Watch P A ρ b Q W G) (hz : z ∈ P.gates)
    (he : ∀ x ∈ P.args z, x ∈ base n ∪ G) (hs : silent P A ρ z) :
    Watch P A ρ b Q W (insert z G) := by
  apply h.skip (hs.good hz)
  intro s hh
  rcases hs with (hf|⟨_,hx,hu,hc⟩)|ha
  · exact hf s
  · exact hc _ (h.calm _ (he _ hx) hu s hh)
  exact same hz (fun x hx => h.calm _ (he _ hx) (ha _ hx) s hh)

theorem must_have_low (h : Good P A ρ z) (hs : ¬silent P A ρ z) : HasLow ρ A z := by
  cases h with
  | flat hh => exact (hs (Or.inl (Or.inl hh))).elim
  | low _ hh => exact hh
  | both _ hh => exact (hs (Or.inr hh)).elim
  | fixed _ hx hh hc => exact (hs (Or.inl (Or.inr ⟨_,hx,hh,hc⟩))).elim

end QGCT.Gap.PairTests.Isolation.ExactOr
