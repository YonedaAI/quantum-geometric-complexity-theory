module

public import QGCT.Gap.IsolationPalette

/-!
# Shared alarm certificates

A certificate computes raw wires with both gate types and
paid negations. Any deviation from their prescribed values
accepts. Each binary merge in that final test costs one.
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

def Stock (a : BitString n) (p : Program signature n k) (x : Wire n) :=
  ∃ y ∈ available interpretation p, y ∘ shift a = x

def Proves (a : BitString n) (f : Wire n) (c : ℕ) :=
  ∃ k, ∃ p : Program signature n k, ∃ W : Finset (Wire n),
    W.Nonempty ∧ (∀ w ∈ W, Stock a p w) ∧ alarm W = f ∧ k + W.card ≤ c + 1

theorem direct (h : f (ground n) = false) (a : BitString n) :
    Proves a f (poolCost {f ∘ shift a}) := by
  obtain ⟨p,hp⟩ := poolCost_spec ({f ∘ shift a} : Pool n)
  refine ⟨_,p,{f},singleton_nonempty _,?_,by rw [alarm_one,normalized_eq h],by simp⟩
  intro w hw
  obtain rfl := mem_singleton.mp hw
  exact ⟨_,hp (Set.mem_singleton _),by funext x; simp [shift_cancel]⟩

variable {S : Pool n}

theorem Encoded.add_normalize (h : Encoded D A S) (hx : x ∈ S) :
    Encoded D A (insert (normalize x) S) := by
  obtain ⟨P,hp⟩ := h
  refine ⟨P,fun w hw => ?_⟩
  rcases Set.mem_insert_iff.mp hw with rfl|hw
  · rw [normalized_eq (normalized _)]
    exact hp _ hx
  exact hp _ hw

theorem Encoded.merge (h : Encoded D A S) (hx : x ∈ S) (hy : y ∈ S)
    (hx' : x (ground n) = false) (hy' : y (ground n) = false)
    (ha : (fun s => x s || y s) ∈ A)
    (hd : Dark D x) (he : Dark D y) :
    Encoded D A (insert (fun s => x s || y s) S) := by
  refine h.binary hx hy ?_ ⟨true,?_⟩ ⟨true,?_⟩ (Or.inr ?_)
  · intro s t hh
    by_contra! hn
    exact hh (congrArg₂ Bool.or hn.1 hn.2)
  · intro s t hs ht
    simp [hs,ht]
  · intro s t hs ht
    simp [hs,ht]
  rw [normalized_eq (by simp [hx',hy']),normalized_eq hx',normalized_eq hy']
  exact ⟨ha,hd,he⟩

theorem merges (hu : U.Nonempty) (hd : ∀ s, D s → DetectorsQuiet U s) :
    ∃ K : Finset (Wire n), K.card + 1 ≤ U.card ∧
    ∀ A S, K ⊆ A → (∀ u ∈ U, u ∈ S) → Encoded D A S → Encoded D A (insert (alarm U) S) := by
  induction U using Finset.induction_on with
  | empty => exact (not_nonempty_empty hu).elim
  | @insert v U hv ih =>
    rw [card_insert_of_notMem hv]
    rcases U.eq_empty_or_nonempty with rfl|hU
    · refine ⟨∅,by simp,?_⟩
      intro A S _ hs h
      rw [insert_empty_eq,alarm_one]
      exact h.add_normalize (hs v (mem_insert_self _ _))
    have hf (s) (hs : D s) : DetectorsQuiet U s := fun _ hw => hd s hs _ (mem_insert_of_mem hw)
    obtain ⟨K,hK,hr⟩ := ih hU hf
    refine ⟨insert (alarm (insert v U)) K,by have := card_insert_le (alarm (insert v U)) K; omega,?_⟩
    intro A S ha hs h
    have hh := hr A S ((subset_insert _ _).trans ha) (fun _ hw => hs _ (mem_insert_of_mem hw)) h
    have hh' := hh.add_normalize (x:=v) (Set.mem_insert_of_mem _ (hs _ (mem_insert_self _ _)))
    have hv' : Dark D (normalize v) := by
      intro s hh
      simp [normalize,hd s hh v (mem_insert_self _ _)]
    have hu' : Dark D (alarm U) := by
      intro s hs
      simp [alarm,hf _ hs]
    have hy : (fun s => normalize v s || alarm U s) ∈ A := by
      rw [← alarm_more]
      exact ha (mem_insert_self _ _)
    have hm := hh'.merge (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (normalized _) (alarm_ground _) hy hv' hu'
    rw [alarm_more]
    exact hm.shrink (Set.insert_subset_insert fun _ hu =>
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hu))

variable {c : ℕ}

theorem diagram (hc : Proves a f c) (ha : ∃ s, f s = true) :
    ∃ A : Finset (Wire n), A.card ≤ n+c ∧ (∀ i, source i ∘ shift a ∈ A) ∧
    ∃ T : Diagram (Negative f) A, T.scheme.Trimmed f := by
  obtain ⟨k,p,U,hu,hs,hf,hb⟩ := hc
  have hd (s) (h : Negative f s) : DetectorsQuiet U s := by
    change f s = false at h
    simpa [← hf,alarm] using h
  obtain ⟨K,hK,h⟩ := merges hu hd
  let A := K ∪ palette a p
  have hp : palette a p ⊆ A := subset_union_right
  have hw (u) (hu' : u ∈ U) : u ∈ palette a p := by
    obtain ⟨x,hx,rfl⟩ := hs _ hu'
    exact in_palette _ hx
  obtain ⟨P,hP⟩ := h A _ subset_union_left hw (encoded _ hp)
  have hh := hP _ (Set.mem_insert _ _)
  rw [normalized_eq (alarm_ground U),hf] at hh
  obtain ⟨s,ha⟩ := ha
  have hn : f ≠ (fun _ => false) := by intro hh; simp [hh] at ha
  obtain ⟨T,hT,_⟩ := P.trim (hh.resolve_left hn)
  refine ⟨A,?_,fun i => hp (primary p a i),T,hT.output,hT.used⟩
  exact (card_union_le K (palette a p)).trans (by have := card_palette a p; omega)

end QGCT.Gap.PairTests.Isolation.Certificate
