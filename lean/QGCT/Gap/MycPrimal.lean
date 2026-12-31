module

public import QGCT.Gap.MycGraph

/-!
# Lifting a multicoloring through the Mycielski construction

For each old color, take b copies extended by the apex and a−b
copies extended by the corresponding shadows. Add b² colors
containing all shadows. The new palette has a²+b² colors and
covers every vertex at least ab times.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

namespace Myc

variable {V I : Type} {G : V → V → Prop} {a b N : ℕ}

def apex (A : Set V) : Set (Next V) :=
  {x | match x with
    | none => True
    | some (.inl v) => v ∈ A
    | some (.inr _) => False}

def both (A : Set V) : Set (Next V) :=
  {x | match x with
    | none => False
    | some (.inl v) | some (.inr v) => v ∈ A}

def copies (V : Type) : Set (Next V) :=
  {x | match x with
    | some (.inr _) => True
    | _ => False}

theorem apex_stable {A : Set V} (ha : Stable G A) : Stable (edge G) (apex A) := by
  rintro (_ | (u | u)) hu (_ | (v | v)) hv
  all_goals first | exact ha _ hu _ hv | contradiction | exact id

theorem both_stable {A : Set V} (ha : Stable G A) : Stable (edge G) (both A) := by
  rintro (_ | (u | u)) hu (_ | (v | v)) hv
  all_goals first | exact ha _ hu _ hv | contradiction | exact id

theorem copies_stable : Stable (edge G) (copies V) := by
  rintro (_ | (u | u)) hu (_ | (v | v)) hv
  all_goals first | contradiction | exact id

def palette (a b : ℕ) (A : Multiset (Set V)) :=
  b • A.map apex + (a-b) • A.map both + (b*b) • ({copies V} : Multiset (Set (Next V)))

theorem palette_valid {A : Multiset (Set V)} (h : Valid G A) :
    Valid (edge G) (palette a b A) := by
  have hh (f : Set V → Set (Next V)) (hf : ∀ I, Stable G I → Stable (edge G) (f I)) :
      Valid (edge G) (A.map f) := by
    intro J hj
    obtain ⟨I,hi,rfl⟩ := Multiset.mem_map.mp hj
    exact hf _ (h _ hi)
  exact valid_add.mpr ⟨valid_add.mpr
    ⟨(hh _ (fun _ => apex_stable)).scale _,(hh _ (fun _ => both_stable)).scale _⟩,
    (valid_single.mpr copies_stable).scale _⟩

theorem palette_card {A : Multiset (Set V)} (ha : A.card = a) (hb : b ≤ a) :
    (palette a b A).card = a*a+b*b := by
  simp only [palette,Multiset.card_add,Multiset.card_nsmul,Multiset.card_map,
    Multiset.card_singleton,mul_one,ha,← add_mul,Nat.add_sub_of_le hb]

theorem palette_hits {A : Multiset (Set V)} (ha : A.card = a) (hb : b ≤ a)
    (hc : ∀ v, b ≤ mass (present v) A) (x : Next V) :
    a*b ≤ mass (present x) (palette a b A) := by
  rw [palette,mass_add,mass_add,mass_smul,mass_smul,mass_smul,mass_single,mass_map,mass_map]
  rcases x with _ | (v | v)
  · have he : mass (present (none : Next V) ∘ apex) A = a := by
      rw [← ha]
      clear ha hc
      induction A using Multiset.induction_on with
      | empty => simp
      | cons I A ih =>
        rw [← Multiset.singleton_add,mass_add,mass_single,Multiset.card_add,
          Multiset.card_singleton,ih]
        simp [present,apex]
    rw [he,mul_comm a b]
    omega
  · have h₁ : present (old v) ∘ apex = present v := by
      funext I
      by_cases h : v ∈ I <;> simp [old,present,apex,h]
    have h₂ : present (old v) ∘ both = present v := by
      funext I
      by_cases h : v ∈ I <;> simp [old,present,both,h]
    change a*b ≤ b * mass (present (old v) ∘ apex) A + (a-b) * mass (present (old v) ∘ both) A + _
    rw [h₁,h₂,← add_mul,Nat.add_sub_of_le hb]
    exact (Nat.mul_le_mul_left _ (hc v)).trans (Nat.le_add_right _ _)
  have h₂ : present (shadow v) ∘ both = present v := by
    funext I
    by_cases h : v ∈ I <;> simp [shadow,present,both,h]
  change a*b ≤ _ + (a-b) * mass (present (shadow v) ∘ both) A + _
  rw [h₂,show present (some (.inr v)) (copies V) = 1 by simp [present,copies],mul_one]
  have he' : (a-b)*b+b*b = a*b := by rw [← add_mul,Nat.sub_add_cancel hb]
  have := Nat.mul_le_mul_left (a-b) (hc v)
  omega

theorem primal (hb : b ≤ a) (h : Coloring G a b) : Coloring (edge G) (a*a+b*b) (a*b) := by
  obtain ⟨A,ha,hv,hc⟩ := h
  exact ⟨palette a b A,palette_card ha hb,palette_valid hv,palette_hits ha hb hc⟩

end Myc

end QGCT.Gap.Slices.Colors
