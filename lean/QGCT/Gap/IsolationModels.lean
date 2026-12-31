module

public import QGCT.Gap.IsolationColors

/-!
# Simulation with raw signs and a shifted reference row

On every row with no alarm, all active colors agree with
the restricted original program. A single additional NOT
suffices at a vertex carrying both orientations.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Certificate

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z : Wire n}
  {A U V : Finset (Wire n)} {a : BitString n} {p : Program signature n k}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {b : BitString r}
  {W B : Finset (Wire r)} {q : Program signature r m}

variable {ρ : Slice n r} {q' : Program signature r k} {u v w : Wire r}
  {G : Finset (Wire n)} {F : Bool → Bool → Bool}


local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

def Models (ρ : Slice n r) (b : BitString r) (q : Program signature r m)
    (W : Finset (Wire r)) (x : Wire n) :=
  ∃ u, Stock b q u ∧ ∀ s, DetectorsQuiet W s → u s = x (ρ.map s)

def Supplies (ρ : Slice n r) (A : Finset (Wire n)) (b : BitString r)
    (q : Program signature r m) (W : Finset (Wire r)) (x : Wire n) :=
  ∀ y ∈ A, normalize y = x → Models ρ b q W y

theorem Supplies.mono (h : Supplies ρ A b q W x)
    (hq : available interpretation q ⊆ available interpretation q') (hw : W ⊆ B) :
    Supplies ρ A b q' B x := by
  intro y hy he
  obtain ⟨u,hu,hv⟩ := h _ hy he
  exact ⟨u,hu.mono hq,fun s hs => hv s (fun _ hz => hs _ (hw hz))⟩

theorem Models.orient (h : Models ρ b q W x) (hx : x ∈ A) :
    ∃ k, ∃ q' : Program signature r k,
      available interpretation q ⊆ available interpretation q' ∧
      Supplies ρ A b q' W (normalize x) ∧ k ≤ m + extra A (normalize x) ∧
      q'.cost bcost = q.cost bcost := by
  by_cases hh : ∀ y ∈ A, normalize y = normalize x → y = x
  · exact ⟨_,q,Set.Subset.rfl,fun y hy he => (hh y hy he).symm ▸ h,Nat.le_add_right _ _,rfl⟩
  push Not at hh
  obtain ⟨z,hz,he,hn⟩ := hh
  have hd := extra_pos hx hz he.symm hn.symm
  obtain ⟨u,hu,hw⟩ := h
  obtain ⟨q',hq,hv,hc⟩ := hu.flip
  refine ⟨_,q',hq,?_,by omega,hc⟩
  intro y hy he
  by_cases ha : x = y
  · subst y; exact ⟨u,hu.mono hq,hw⟩
  rw [same_orientation he.symm ha]
  exact ⟨_,hv,fun s hs => congrArg Bool.not (hw s hs)⟩

structure Monitor (ρ : Slice n r) (A : Finset (Wire n)) (b : BitString r)
    (q : Program signature r m) (W : Finset (Wire r)) (G : Finset (Wire n)) : Prop where
  stock : ∀ w ∈ W, Stock b q w
  safe : ∀ s, ρ.dark s → DetectorsQuiet W s
  calm : ∀ x ∈ base n ∪ G, ρ.Cold x → ∀ s, DetectorsQuiet W s → x (ρ.map s) = x (ρ.map (ground r))
  live : ∀ x ∈ base n ∪ G, ρ.Live x → Supplies ρ A b q W x

def Realizes (ρ : Slice n r) (A : Finset (Wire n)) (b : BitString r)
    (G : Finset (Wire n)) (c d : ℕ) :=
  ∃ m, ∃ q : Program signature r m, ∃ W, Monitor ρ A b q W G ∧ m + W.card ≤ c ∧
    q.cost bcost + W.card ≤ d

theorem Monitor.extend (h : Monitor ρ A b q W G)
    (hq : available interpretation q ⊆ available interpretation q')
    (hz : ρ.Live z) (hs : Supplies ρ A b q' W z) :
    Monitor ρ A b q' W (insert z G) := by
  refine ⟨fun w hw => (h.stock _ hw).mono hq,h.safe,?_,?_⟩
  · intro x hx
    rw [union_insert,mem_insert] at hx
    rcases hx with rfl|hx
    · exact fun hh => (hz hh).elim
    exact h.calm _ hx
  intro x hx
  rw [union_insert,mem_insert] at hx
  rcases hx with rfl|hx
  · exact fun _ => hs
  exact fun hh => (h.live _ hx hh).mono hq Finset.Subset.rfl

theorem Monitor.skip (h : Monitor ρ A b q W G) (hz : ρ.Cold z)
    (hs : ∀ s, DetectorsQuiet W s → z (ρ.map s) = z (ρ.map (ground r))) :
    Monitor ρ A b q W (insert z G) := by
  refine ⟨h.stock,h.safe,?_,?_⟩
  · intro x hx
    rw [union_insert,mem_insert] at hx
    rcases hx with rfl|hx
    · exact fun _ => hs
    exact h.calm _ hx
  intro x hx
  rw [union_insert,mem_insert] at hx
  rcases hx with rfl|hx
  · exact fun hh => (hh hz).elim
  exact h.live _ hx

theorem Monitor.save (h : Monitor ρ A b q W G) (hx : x ∈ base n ∪ G) (hy : y ∈ base n ∪ G)
    (hd : Depends z x y) (hn : ¬ (ρ.Live x ∧ ρ.Live y)) (hz : ρ.Cold z)
    (s : BitString r) (hs : DetectorsQuiet W s) : z (ρ.map s) = z (ρ.map (ground r)) := by
  rcases not_and_or.mp hn with ha|ha
  · have hc : ρ.Cold x := by_contra ha
    exact hz.variation hd hc (h.calm _ hx hc _ hs) (fun hh => h.calm _ hy hh _ hs)
  have hc : ρ.Cold y := by_contra ha
  exact hz.variation (fun a b he => (hd a b he).symm) hc
    (h.calm _ hy hc _ hs) (fun hh => h.calm _ hx hh _ hs)

theorem Monitor.detect (h : Monitor ρ A b q W G)
    (hq : available interpretation q ⊆ available interpretation q') (hu : Stock b q' u)
    (hv : ∀ s, DetectorsQuiet W s → u s = z (ρ.map s)) (hz : ρ.Cold (normalize z)) :
    Monitor ρ A b q' (insert u W) (insert (normalize z) G) := by
  have hq' (s : BitString r) (hs : DetectorsQuiet (insert u W) s) : DetectorsQuiet W s :=
    fun _ hw => hs _ (mem_insert_of_mem hw)
  refine ⟨?_,?_,?_,?_⟩
  · intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact hu
    exact (h.stock _ hw).mono hq
  · intro s hs w hw
    rcases mem_insert.mp hw with rfl|hw
    · rw [hv s (h.safe s hs),hv _ (quiet_zero W)]
      simpa [normalize] using hz s hs
    exact h.safe _ hs w hw
  · intro x hx hc s hs
    rw [union_insert,mem_insert] at hx
    rcases hx with rfl|hx
    · have hh := (hv s (hq' _ hs)).symm.trans
        ((hs u (mem_insert_self _ _)).trans (hv _ (quiet_zero W)))
      simp [normalize,hh]
    exact h.calm x hx hc s (hq' _ hs)
  intro x hx
  rw [union_insert,mem_insert] at hx
  rcases hx with rfl|hx
  · exact fun hh => (hh hz).elim
  exact fun hh => (h.live _ hx hh).mono hq (subset_insert _ _)

end QGCT.Gap.PairTests.Isolation.Certificate
