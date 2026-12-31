module

public import QGCT.Gap.ZoneCompletion

/-!
# A last-gate obstruction for simultaneous outputs

If all non-input slots are occupied by the requested targets,
the last new target would have to be made from inputs and other
targets alone. Excluding this possibility forces a residual
empty slot. Conversely a single empty slot suffices whenever the
individual targets can each be built in one slot.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Zone

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {D : Set (Pool n)} {p q : Pool n → ℚ} {r a : ℚ}

open Balance (paid mem_paid)
variable {A B : Multiset (Pool n)} {m : Move (Pool n)}

def narrow (n d : ℕ) := {S : Pool n | (paid S).card ≤ d}

theorem narrow_down (n d : ℕ) : Down (narrow n d) where
  initial := by simp [narrow,Balance.paid_inputs]
  lower := fun ht he => (card_le_card (Balance.paid_mono he)).trans ht

theorem saturated (ht : (paid T).card = d) (hs : S ∈ narrow n d) (he : T ⊆ S) :
    S ⊆ T ∪ inputs n := by
  have hh : paid T = paid S := eq_of_subset_of_card_le (Balance.paid_mono he) (by
    rw [ht]; exact hs)
  intro f hf
  by_cases hi : f ∈ inputs n
  · exact Or.inr hi
  have hm : f ∈ paid T := by rw [hh]; exact (mem_paid _ _).mpr ⟨hf,hi⟩
  exact Or.inl ((mem_paid _ _).mp hm).1

structure Locked (T : Pool n) : Prop where
  initial : ¬T ⊆ inputs n
  last : ∀ (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n),
    (∀ i, v i ∈ T ∪ inputs n) → applyGate o v ∈ T → ∃ i, v i = applyGate o v

def Missing (T : Pool n) (A : Multiset (Pool n)) := ∃ S ∈ A, ¬ T ⊆ S

@[simp] theorem missing_one : Missing T {S} ↔ ¬T ⊆ S := by simp [Missing]

@[simp] theorem missing_add : Missing T (A+B) ↔ Missing T A ∨ Missing T B := by
  simp only [Missing,Multiset.mem_add]
  grind

namespace Locked

variable (h : Locked T) (ht : (paid T).card = d)

include h ht

theorem gate (hs : ¬ T ⊆ S) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ S) (hu : insert (applyGate o v) S ∈ narrow n d) :
    ¬ T ⊆ insert (applyGate o v) S := by
  intro he
  obtain ⟨f,hf,hn⟩ := Set.not_subset.mp hs
  have hh := (Set.mem_insert_iff.mp (he hf)).resolve_right hn
  subst f
  obtain ⟨i,hi⟩ := h.last o v (fun i => saturated ht hu he (Set.mem_insert_of_mem _ (hv i))) hf
  exact hn (hi ▸ hv i)

theorem move (hm : m ∈ moves (narrow n d)) (ha : Missing T m.take) :
    Missing T m.give := by
  obtain ⟨hr,_,hg⟩ := mem_moves.mp hm
  rcases (mem_rules _).mp hr with rfl|⟨S,U,he,rfl⟩|⟨S,U,rfl⟩|⟨S,o,v,hv,rfl⟩
  · exact missing_one.mpr h.initial
  · exact missing_one.mpr fun ht => missing_one.mp ha (ht.trans he)
  · apply missing_add.mpr
    right
    apply missing_one.mpr
    intro he
    rcases missing_add.mp ha with hs|hu
    · exact missing_one.mp hs (he.trans Set.inter_subset_left)
    exact missing_one.mp hu (he.trans Set.inter_subset_right)
  exact missing_one.mpr (h.gate ht (missing_one.mp ha) o v hv (kept_one.mp hg))

theorem finish (hr : Run (moves (narrow n d)) A B c) (ha : Missing T A) : Missing T B := by
  induction hr with
  | refl => exact ha
  | cons m hm Z _ ih =>
    apply ih
    exact missing_add.mpr ((missing_add.mp ha).imp_left (h.move ht hm))

theorem cannot_complete (hn : 0 < N) :
    ¬ Run (moves (narrow n d)) (N • {∅}) (N • {T}) c := by
  intro hr
  have he : Missing T (N • {∅}) := ⟨∅,by simp [hn.ne'],fun hs =>
    h.initial (hs.trans (Set.empty_subset _))⟩
  obtain ⟨S,hs,hf⟩ := h.finish ht hr he
  have hh : S = T := by simpa [hn.ne'] using hs
  exact hf hh.ge

end Locked

theorem assemble (h : Down D) (F : Finset (BooleanFunction n)) (hf : (F : Pool n) ∈ D)
    (hl : ∀ f ∈ F, Run (moves D) {∅} {{f}} c) :
    Run (moves D) ({∅}+{∅}) ({∅}+{(F : Pool n)}) (F.card*c) := by
  induction F using Finset.induction_on with
  | empty => simp only [coe_empty,card_empty,zero_mul]; exact .refl _
  | @insert f F he ih =>
    rw [coe_insert] at hf ⊢
    have hs := h.lower hf (Set.subset_insert f ↑F)
    have hu := h.lower hf (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    have ha := ih hs (fun g hg => hl g (mem_insert_of_mem hg))
    have hb := (hl f (mem_insert_self _ _)).right {(F:Pool n)}
    have hi := h.lower hu (Set.inter_subset_left : ({f} : Pool n) ∩ F ⊆ {f})
    have hc : Run (moves D) ({{f}} + {(F:Pool n)}) ({{f} ∪ (F:Pool n)} + {{f} ∩ (F:Pool n)}) 0 :=
      Run.single (exchange {f} ↑F) (mem_moves.mpr
        ⟨(mem_rules _).mpr (.inr (.inr (.inl ⟨_,_,rfl⟩))),
          kept_add.mpr ⟨kept_one.mpr hu,kept_one.mpr hs⟩,
          kept_add.mpr ⟨kept_one.mpr (by rw [Set.singleton_union]; exact hf),kept_one.mpr hi⟩⟩)
    have hx : ({f} : Pool n) ∩ F = ∅ := by ext g; simp; grind
    rw [Set.singleton_union,hx,add_comm _ ({∅} : Multiset (Pool n))] at hc
    rw [card_insert_of_notMem he,Nat.succ_mul]
    simpa only [add_zero] using (ha.trans hb).trans hc

end QGCT.Gap.Library.Zone
