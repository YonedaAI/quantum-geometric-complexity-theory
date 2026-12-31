module

public import QGCT.Gap.LiftDigits

/-!
# All binary digits of a count with a linear gate budget

Use a full adder on three votes and pass the carry to the next
column. At most floor(L/2) votes remain for the recursive call.
The same circuit retains the low bit at every level.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Voting

variable {n r : ℕ} {S : Pool n} {fs : List (BooleanFunction n)} {p : BooleanFunction n}

def leastBit : BooleanFunction n → List (BooleanFunction n) → BooleanFunction n
  | p, [] => p
  | p, [f] => pairBit p f
  | p, f :: g :: fs => leastBit (Voting.parity p f g) fs

theorem column (p : BooleanFunction n) (fs : List (BooleanFunction n)) (x : BitString n) :
    tally (p :: fs) x = (leastBit p fs x).toNat + 2*tally (halve 0 p fs) x := by
  match fs with
  | [] => simp [leastBit,halve,tally]
  | [f] => cases hp : p x <;> cases hf : f x <;> simp [leastBit,halve,tally,pairBit,hp,hf]
  | f :: g :: fs =>
    have h₁ := adder_identity p f g x
    have h₂ := column (Voting.parity p f g) fs x
    simp only [tally,leastBit,halve] at h₂ ⊢
    omega

theorem column_length (p : BooleanFunction n) (fs : List (BooleanFunction n)) :
    (halve 0 p fs).length = (fs.length+1)/2 := by
  match fs with
  | [] => simp [halve]
  | [f] => simp [halve]
  | f :: g :: fs =>
    have hh := column_length (Voting.parity p f g) fs
    simp only [halve,List.length_cons]
    omega

theorem column_cost {S : Pool n} {fs : List (BooleanFunction n)} {p : BooleanFunction n}
    (hp : p ∈ S) (hf : wires fs ⊆ S) :
    Synthesis interpretation S (insert (leastBit p fs) (wires (halve 0 p fs)))
      (9*((fs.length+1)/2)) := by
  match fs with
  | [] => simpa [leastBit,halve,wires] using (Synthesis.of_mem hp)
  | [f] =>
    have ht := half_adder hp (hf (show f ∈ wires [f] from List.mem_cons_self))
    exact ht.mono Set.Subset.rfl (by simp [leastBit,halve,wires]; exact Set.Subset.rfl) (by simp)
  | f :: g :: fs =>
    have h₁ := hf (show f ∈ wires (f :: g :: fs) from List.mem_cons_self)
    have h₂ := hf (show g ∈ wires (f :: g :: fs) from List.mem_cons_of_mem _ List.mem_cons_self)
    let A : Pool n := {Voting.parity p f g,Voting.carry p f g}
    have ht := column_cost (S := S ∪ A) (p := Voting.parity p f g) (fs := fs)
      (Or.inr (Set.mem_insert _ _))
      (fun _ h => Or.inl (hf (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
    refine ((full_adder hp h₁ h₂).comp ht).mono Set.Subset.rfl ?_ ?_
    · rintro y (rfl | h)
      · exact Or.inr (Set.mem_insert _ _)
      rw [halve] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (by simp)
      exact Or.inr (Set.mem_insert_of_mem _ h)
    simp only [List.length_cons]
    omega

def digits : (r : ℕ) → List (BooleanFunction n) → BitString n → BitString r
  | 0, _, _ => Fin.elim0
  | _+1, [], _ => fun _ => false
  | r+1, p :: fs, x => Fin.cons (leastBit p fs x) (digits r (halve 0 p fs) x)

theorem value_empty (r : ℕ) : value r (fun _ => false) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [value,show lowerBits (fun _ => false) = (fun _ : Fin r => false) by rfl,ih]; rfl

theorem digits_correct (x : BitString n) (h : tally fs x < 2^r) :
    value r (digits r fs x) = tally fs x := by
  induction r generalizing fs with
  | zero => rw [pow_zero] at h; rw [value]; omega
  | succ r ih =>
    cases fs with
    | nil => rw [digits,value_empty]; rfl
    | cons p fs =>
      rw [digits,value_cons]
      have he := column p fs x
      rw [pow_succ] at h
      rw [ih (by omega),← he]

theorem digits_synthesis (r : ℕ) (h : wires fs ⊆ S) :
    Synthesis interpretation S (coordinates (digits r fs)) (9*fs.length+1) := by
  induction r generalizing S fs with
  | zero =>
    apply (Synthesis.of_subset (show (∅ : Pool n) ⊆ S from Set.empty_subset _)).mono
      Set.Subset.rfl _ (Nat.zero_le _)
    rintro _ ⟨i,rfl⟩
    exact Fin.elim0 i
  | succ r ih =>
    cases fs with
    | nil =>
      refine (Synthesis.const false).mono Set.Subset.rfl ?_ (by simp)
      rintro _ ⟨i,rfl⟩
      rfl
    | cons p fs =>
      have hc := column_cost (p := p) (fs := fs) (h List.mem_cons_self)
        (fun _ hv => h (List.mem_cons_of_mem _ hv))
      let T := insert (leastBit p fs) (wires (halve 0 p fs))
      have hh := ih (S := S ∪ T) (fs := halve 0 p fs)
        (Set.Subset.trans (Set.subset_insert _ _) Set.subset_union_right)
      refine (hc.comp hh).mono Set.Subset.rfl ?_ ?_
      · rintro _ ⟨i,rfl⟩
        induction i using Fin.cases with
        | zero => exact Or.inl (Set.mem_insert _ _)
        | succ i => exact Or.inr ⟨i,funext fun x => by simp [digits]⟩
      rw [column_length,List.length_cons]
      omega

end QGCT.Gap.Slices.Lift
