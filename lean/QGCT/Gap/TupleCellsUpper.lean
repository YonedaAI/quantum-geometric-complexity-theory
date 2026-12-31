module

public import QGCT.Gap.TupleCells

/-!
# A common decoder near the cost of naming the outputs

On 2d address bits use two d-bit libraries and a single AND
for each of the 4ᵈ labels, after computing the translated
address once. The estimate holds for every batch size.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


open Lift (Post)

def library (k : ℕ) : Pool k := Set.range fun w : BitString k =>
  fun x : BitString k => decide (x = w)

def setup (d : ℕ) := d + 2^d*(d-1)

theorem build (hd : 0 < d) :
    Synthesis interpretation (inputs (d+d)) (library (d+d)) (setup d+(setup d+2^(d+d))) := by
  let l (i : Fin d) (x : BitString (d+d)) := x (i.castAdd d)
  let r (i : Fin d) (x : BitString (d+d)) := x (Fin.natAdd d i)
  have hl : Synthesis interpretation (inputs _) (low l) (setup d) :=
    block_library l (fun _ => ⟨_,rfl⟩) hd
  have hr : Synthesis interpretation (inputs _ ∪ low l) (low r) (setup d) :=
    block_library r (fun _ => Or.inl ⟨_,rfl⟩) hd
  apply hl.trans
  apply hr.trans
  let a := fun w : BitString (d+d) => fun x : BitString (d+d) => decide (x=w)
  let U := inputs (d+d) ∪ low l ∪ low r
  have hh (w) : Synthesis interpretation U {a w} 1 := by
    have h₁ : matchWord l (w ∘ Fin.castAdd d) ∈ U := Or.inl (Or.inr ⟨_,rfl⟩)
    have h₂ : matchWord r (w ∘ Fin.natAdd d) ∈ U := Or.inr ⟨_,rfl⟩
    have he : a w = fun x => matchWord l (w ∘ Fin.castAdd d) x &&
        matchWord r (w ∘ Fin.natAdd d) x := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [a,matchWord,decide_eq_true_eq,Bool.and_eq_true]
      constructor
      · rintro rfl
        exact ⟨rfl,rfl⟩
      rintro ⟨h₁,h₂⟩
      funext i
      cases i using Fin.addCases with
      | left i => exact congrFun h₁ i
      | right i => exact congrFun h₂ i
    rw [he]
    exact (Synthesis.of_mem h₁).and (Synthesis.of_mem h₂)
  simpa [a,library,U] using Synthesis.family a (fun _ => 1) hh

def supplied (f : BooleanFunction n) (k : ℕ) := inputs _ ∪ {f ∘ Bundle.trim n k}

theorem single_xor (f : BooleanFunction n) (i : Fin k) :
    Post (supplied f k) (fun x => channel f k x i) 4 := by
  let u := Bundle.key n i
  let v := f ∘ Bundle.trim n k
  have hu : Post (supplied f k) u 0 := Post.wire (Or.inl ⟨_,rfl⟩)
  have hv : Post (supplied f k) v 0 := Post.wire (Or.inr rfl)
  have he : (fun x => channel f k x i) = fun x => (u x || v x) && (!(u x && v x)) := by
    funext x
    change (u x ^^ v x) = _
    cases u x <;> cases v x <;> rfl
  rw [he]
  exact (hu.or hv).and (hu.and hv).neg

theorem channel_bound (f : BooleanFunction n) (k : ℕ) :
    Bound (Voting.coordinates (channel f k)) {f} 1 (4*k) := by
  have hh := Sparse.after (y:=fun i : Fin k => fun x => channel f k x i)
    (w:=fun _ => 4) (S:=supplied f k) (single_xor f)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm k 4] at hh
  intro N
  apply (hh N).trans
  rw [one_mul,one_mul]
  apply Nat.add_le_add_right
  apply (batch_relative (T:={f ∘ Bundle.trim n k}) Set.Subset.rfl N).trans
  exact Lift.batch_project _ (projections (Fin.castAdd k)) _ _

def slack (d : ℕ) := 4*(d+d)+setup d+setup d

theorem upper (f : BooleanFunction n) (hd : 0 < d) :
    Bound (cells f (d+d)) {f} 1 (2^(d+d)+slack d) := by
  intro N
  have hi : cells f (d+d) ⊆ (fun h => h ∘ channel f (d+d)) '' library (d+d) := by
    rintro _ ⟨w,rfl⟩
    exact ⟨_,Set.mem_range_self w,rfl⟩
  apply ((Lift.batch_mono hi N).trans (Voting.batch_substitution _ _ _)).trans
  apply (Nat.add_le_add (channel_bound f _ N) ((batchCost_upper _ _).trans
    (Nat.mul_le_mul_left N (cost_from_inputs (build hd))))).trans_eq
  unfold slack
  ring

end Cells

end QGCT.Gap.Tuple