module

public import QGCT.Voting.Adders

/-!
# Halving a threshold test

Each full adder removes two votes from the low column and supplies one
carry to the next column. For the last two votes, the parity of the
threshold determines whether to keep their conjunction or disjunction.
The intermediate list is at most half as long, rounded up. The identity
allows any number of incoming high bits.
-/

@[expose] public section

namespace QGCT.Voting

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {n : ℕ} {S : Pool n}

/-- A list representation keeps duplicate votes. -/
def tally : List (BooleanFunction n) → BitString n → ℕ
  | [], _ => 0
  | f :: fs, x => (f x).toNat + tally fs x

def wires (fs : List (BooleanFunction n)) : Pool n := {y | y ∈ fs}

def halve (k : ℕ) : BooleanFunction n → List (BooleanFunction n) → List (BooleanFunction n)
  | p, [] => if k % 2 = 1 then [p] else []
  | p, [f] => if k % 2 = 1 then [fun x => p x || f x] else [fun x => p x && f x]
  | p, f :: g :: fs => carry p f g :: halve k (parity p f g) fs

theorem halve_length (k : ℕ) (p : BooleanFunction n) (fs : List (BooleanFunction n)) :
    (halve k p fs).length ≤ (fs.length + 2) / 2 := by
  match fs with
  | [] => rw [halve]; split <;> simp
  | [f] => rw [halve]; split <;> simp
  | f :: g :: fs =>
    have h := halve_length k (parity p f g) fs
    simp only [halve, List.length_cons]
    omega

theorem halve_correct (k : ℕ) (p : BooleanFunction n) (fs : List (BooleanFunction n))
    (x : BitString n) (a : ℕ) :
    k ≤ tally (p :: fs) x + 2*a ↔ (k+1)/2 ≤ tally (halve k p fs) x + a := by
  match fs with
  | [] =>
    rw [halve]
    split <;> cases hp : p x <;> simp [tally, hp] <;> omega
  | [f] =>
    rw [halve]
    split <;> cases hp : p x <;> cases hf : f x <;> simp [tally, hp, hf] <;> omega
  | f :: g :: fs =>
    have he := adder_identity p f g x
    have h := halve_correct k (parity p f g) fs x ((carry p f g x).toNat + a)
    simp only [halve, tally] at h ⊢
    omega

theorem halve_synthesis {S : Pool n} (k : ℕ) (p : BooleanFunction n) (fs : List (BooleanFunction n))
    (hp : p ∈ S) (hs : wires fs ⊆ S) :
    Synthesis interpretation S (wires (halve k p fs)) (9 * ((fs.length + 1) / 2)) := by
  match fs with
  | [] =>
    rw [halve, List.length_nil, show 9 * ((0+1)/2) = 0 by decide]
    split
    · exact Synthesis.of_subset (show wires [p] ⊆ S from by simpa [wires] using hp)
    · exact Synthesis.of_subset hs
  | [f] =>
    have hf := hs (show f ∈ wires [f] from List.mem_cons_self)
    rw [halve]
    split
    · exact ((Synthesis.of_mem hp).or (Synthesis.of_mem hf)).mono
        Set.Subset.rfl (by simp [wires]) (by simp)
    · exact ((Synthesis.of_mem hp).and (Synthesis.of_mem hf)).mono
        Set.Subset.rfl (by simp [wires]) (by simp)
  | f :: g :: fs =>
    have hf := hs (show f ∈ wires (f :: g :: fs) from List.mem_cons_self)
    have hg := hs (show g ∈ wires (f :: g :: fs) from List.mem_cons_of_mem _ List.mem_cons_self)
    let A : Pool n := {parity p f g, carry p f g}
    have h := halve_synthesis (S := S ∪ A) k (parity p f g) fs
      (Set.mem_union_right _ (Set.mem_insert _ _))
      (fun _ hy => Set.mem_union_left _ (hs (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))))
    refine ((full_adder hp hf hg).comp h).mono Set.Subset.rfl ?_ ?_
    · intro y hy
      rw [halve] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl (by simp)
      · exact Or.inr hy
    · simp only [List.length_cons]
      omega

end QGCT.Voting
