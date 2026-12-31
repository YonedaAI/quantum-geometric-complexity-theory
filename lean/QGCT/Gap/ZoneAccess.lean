module

public import QGCT.Gap.ZoneAbundance

/-!
# Accessibility inside a confined family of pools

A state may need auxiliary empty slots to be prepared. Reachability
with any finite number of such slots is closed under all allowed
moves and under forgetting. Removing the other states preserves
these preparation runs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Zone

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {D : Set (Pool n)} {p q : Pool n → ℚ} {r a : ℚ}

variable {A B : Multiset (Pool n)} {m : Move (Pool n)} {E : Set (Pool n)}

def reachable (D : Set (Pool n)) := {S | S ∈ D ∧ ∃ (k c : ℕ),
  Run (moves D) (k • {∅} + {∅}) (k • {∅} + {S}) c}

theorem subset : reachable D ⊆ D := fun _ h => h.1

theorem follow (hs : S ∈ reachable D) (ht : T ∈ D) (hr : Run (moves D) {S} {T} c) :
    T ∈ reachable D := by
  obtain ⟨_,k,a,ha⟩ := hs
  exact ⟨ht,k,a+c,ha.trans (hr.left _)⟩

theorem discard_run (hs : S ∈ D) (ht : T ∈ D) (he : T ⊆ S) :
    Run (moves D) {S} {T} 0 :=
  Run.single (Batch.discard S T) (mem_moves.mpr
    ⟨(mem_rules _).mpr (.inr (.inl ⟨S,T,he,rfl⟩)),kept_one.mpr hs,kept_one.mpr ht⟩)

structure Closed (D E : Set (Pool n)) : Prop extends Down E where
  subset : E ⊆ D
  union {S T : Pool n} : S ∈ E → T ∈ E → S ∪ T ∈ D → S ∪ T ∈ E
  gate {S : Pool n} (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n) :
    S ∈ E → (∀ i, v i ∈ S) → insert (applyGate o v) S ∈ D → insert (applyGate o v) S ∈ E

namespace Down

variable (h : Down D)

include h

theorem reset (hs : S ∈ D) : Run (moves D) {S} {∅} 0 :=
  discard_run hs h.empty (Set.empty_subset _)

theorem reset_all (hz : Kept D A) : Run (moves D) A (A.card • {∅}) 0 := by
  induction A using Multiset.induction_on with
  | empty => simp only [Multiset.card_zero,zero_smul]; exact .refl _
  | cons a Z ih =>
    rw [Multiset.card_cons,succ_nsmul',← Multiset.singleton_add]
    rw [← Multiset.singleton_add,kept_add,kept_one] at hz
    exact (h.reset hz.1).add (ih hz.2)

theorem base : ∅ ∈ reachable D := ⟨h.empty,0,0,.refl _⟩

theorem downward : Down (reachable D) where
  initial := follow h.base h.initial (Run.single (seed n)
    (mem_moves.mpr ⟨(mem_rules _).mpr (.inl rfl),kept_one.mpr h.empty,kept_one.mpr h.initial⟩))
  lower := by
    intro S T ht he
    have hs := h.lower ht.1 he
    exact follow ht hs (discard_run ht.1 hs he)

theorem exchange (hs : S ∈ reachable D) (ht : T ∈ reachable D) (hu : S ∪ T ∈ D) :
    S ∪ T ∈ reachable D := by
  have hi := h.lower hs.1 (Set.inter_subset_left : S ∩ T ⊆ S)
  have hr : Run (moves D) ({S}+{T}) ({S ∪ T}+{S ∩ T}) 0 :=
    Run.single (Batch.exchange S T) (mem_moves.mpr
      ⟨(mem_rules _).mpr (.inr (.inr (.inl ⟨S,T,rfl⟩))),
        kept_add.mpr ⟨kept_one.mpr hs.1,kept_one.mpr ht.1⟩,
        kept_add.mpr ⟨kept_one.mpr hu,kept_one.mpr hi⟩⟩)
  have hw := hr.trans ((h.reset hi).left {S ∪ T})
  obtain ⟨_,k,a,ha⟩ := hs
  obtain ⟨_,l,b,hb⟩ := ht
  have hc := ha.add hb
  rw [add_add_add_comm,add_add_add_comm _ ({S} : Multiset (Pool n))] at hc
  have he := hc.trans (hw.left _)
  refine ⟨hu,k+l+1,a+b+(0+0),?_⟩
  rw [succ_nsmul,add_nsmul,add_assoc,add_assoc]
  rw [add_comm ({S ∪ T} : Multiset (Pool n))] at he
  simpa only [add_assoc] using he

theorem closure : Closed D (reachable D) where
  toDown := h.downward
  subset := subset
  union := h.exchange
  gate o v hs hv ho := follow hs ho (Run.single (Batch.gate _ o v)
    (mem_moves.mpr ⟨(mem_rules _).mpr (.inr (.inr (.inr ⟨_,o,v,hv,rfl⟩))),
      kept_one.mpr hs.1,kept_one.mpr ho⟩))

end Down

namespace Closed

variable (h : Closed D E)

include h

theorem transfer (hm : m ∈ moves D) (ht : Kept E m.take) : m ∈ moves E := by
  obtain ⟨hr,_,hg⟩ := mem_moves.mp hm
  refine mem_moves.mpr ⟨hr,ht,?_⟩
  rcases (mem_rules _).mp hr with rfl|⟨S,T,he,rfl⟩|⟨S,T,rfl⟩|⟨S,o,v,hv,rfl⟩
  · exact kept_one.mpr h.initial
  · exact kept_one.mpr (h.lower (kept_one.mp ht) he)
  · obtain ⟨hs,ht⟩ := kept_add.mp ht
    exact kept_add.mpr ⟨kept_one.mpr (h.union (kept_one.mp hs) (kept_one.mp ht)
      (kept_one.mp (kept_add.mp hg).1)),kept_one.mpr (h.lower (kept_one.mp hs)
        Set.inter_subset_left)⟩
  exact kept_one.mpr (h.gate o v (kept_one.mp ht) hv (kept_one.mp hg))

theorem restrict (hr : Run (moves D) A B c) (ha : Kept E A) : Run (moves E) A B c := by
  induction hr with
  | refl => exact .refl _
  | cons m hm Z _ ih =>
    obtain ⟨ht,hz⟩ := kept_add.mp ha
    have he := h.transfer hm ht
    exact .cons _ he _ (ih (kept_add.mpr ⟨(mem_moves.mp he).2.2,hz⟩))

end Closed

theorem kept_copies (hs : S ∈ D) (k : ℕ) : Kept D (k • {S}) := by
  induction k with
  | zero => simp [Kept]
  | succ k ih => rw [succ_nsmul]; exact kept_add.mpr ⟨ih,kept_one.mpr hs⟩

def Prepared (D : Set (Pool n)) := ∀ S ∈ D, ∃ (k c : ℕ),
  Run (moves D) (k • {∅} + {∅}) (k • {∅} + {S}) c

theorem Down.prepared (h : Down D) : Prepared (reachable D) := by
  rintro S ⟨_,k,c,hc⟩
  exact ⟨k,c,h.closure.restrict hc (kept_add.mpr
    ⟨kept_copies h.base k,kept_one.mpr h.base⟩)⟩

end QGCT.Gap.Library.Zone
