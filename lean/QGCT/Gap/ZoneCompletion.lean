module

public import QGCT.Gap.ZoneBuffer

/-!
# A reserve-free completion must contain a single-slot derivation

Track a single accessible pool. At an exchange follow the
intersection. This proves that, for all domains,
feasibility of completing all slots is independent of their
positive number. It gives no such restriction on buffered runs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Zone

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {D : Set (Pool n)} {p q : Pool n → ℚ} {r a : ℚ}

variable {A B : Multiset (Pool n)} {m : Move (Pool n)}

def Seen (D : Set (Pool n)) (A : Multiset (Pool n)) (k : ℕ) :=
  ∃ S ∈ A, ∃ d ≤ k, Run (moves D) {∅} {S} d

theorem seen_one : Seen D {S} k ↔ ∃ d ≤ k, Run (moves D) {∅} {S} d := by simp [Seen]

theorem seen_add : Seen D (A+B) k ↔ Seen D A k ∨ Seen D B k := by
  simp only [Seen,Multiset.mem_add]
  grind

theorem Seen.mono (h : Seen D A k) (he : k ≤ b) : Seen D A b := by
  obtain ⟨S,hs,d,hd,hr⟩ := h
  exact ⟨S,hs,d,hd.trans he,hr⟩

theorem Seen.follow (h : Seen D {S} k) (hr : Run (moves D) {S} {T} c) :
    Seen D {T} (k+c) := by
  obtain ⟨d,hd,hu⟩ := seen_one.mp h
  exact seen_one.mpr ⟨_,Nat.add_le_add_right hd c,hu.trans hr⟩

theorem Seen.move (hm : m ∈ moves D) (h : Seen D m.take k) :
    Seen D m.give (k+m.cost) := by
  obtain ⟨hr,ht,hg⟩ := mem_moves.mp hm
  have hu := Run.single _ hm
  rcases (mem_rules _).mp hr with rfl|⟨S,T,_,rfl⟩|⟨S,T,rfl⟩|⟨S,o,v,_,rfl⟩
  · exact h.follow hu
  · exact h.follow hu
  · obtain ⟨hs,ht⟩ := kept_add.mp ht
    have hi := kept_one.mp (kept_add.mp hg).2
    apply seen_add.mpr
    right
    rcases seen_add.mp h with hs'|ht'
    · exact hs'.follow (discard_run (kept_one.mp hs) hi Set.inter_subset_left)
    exact ht'.follow (discard_run (kept_one.mp ht) hi Set.inter_subset_right)
  exact h.follow hu

theorem Seen.finish (h : Seen D A k) (hr : Run (moves D) A B c) :
    Seen D B (k+c) := by
  induction hr generalizing k with
  | refl => simpa only [add_zero] using h
  | cons m hm Z _ ih =>
    rw [← Nat.add_assoc]
    apply ih
    apply seen_add.mpr
    rcases seen_add.mp h with ht|hz
    · exact .inl (ht.move hm)
    exact .inr (hz.mono (Nat.le_add_right _ _))

theorem complete_all (hn : 0 < N) (hr : Run (moves D) (N • {∅}) (N • {T}) c) :
    ∃ d ≤ c, Run (moves D) {∅} {T} d := by
  have he : Seen D (N • {∅}) 0 := ⟨∅,by simp [hn.ne'],0,le_rfl,.refl _⟩
  obtain ⟨S,hs,d,hd,hu⟩ := he.finish hr
  have hh : S = T := by simpa [hn.ne'] using hs
  subst S
  exact ⟨d,by omega,hu⟩

theorem complete_iff (hn : 0 < N) :
    (∃ c, Run (moves D) (N • {∅}) (N • {T}) c) ↔
      ∃ d, Run (moves D) {∅} {T} d := by
  constructor
  · rintro ⟨_,hr⟩
    obtain ⟨d,_,hu⟩ := complete_all hn hr
    exact ⟨d,hu⟩
  rintro ⟨d,hu⟩
  exact ⟨_,hu.smul N⟩

end QGCT.Gap.Library.Zone
