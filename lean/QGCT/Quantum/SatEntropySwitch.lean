module

public import QGCT.Quantum.SatEntropyCorrection
public import QGCT.Quantum.SatEntropyErrors
import CslibFrontier.Computability.Circuit.FanIn

/-!
# A movable sign forcing an error at an unread input

One bit in a pair of clauses on name 0 changes satisfiability between
any two blocks of units satisfied by the all-true assignment. The
position of that bit is seven past the end of the first block.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Function Asymptotics
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open QGCT.Quantum.SatRoute QGCT.Quantum.SatRobust
open scoped Classical

namespace QGCT.Quantum.SatEntropy

variable {d L M n i j k p q a b m r : ℕ} {F G : CNF ℕ}
variable {σ : Signature} {B : Interpretation σ Bool} {C : Circuit σ L 1}

def switchRows (s : Bool) : CNF ℕ := [[(0,s)],[(0,true)]]

lemma switch_code (s : Bool) :
    encCNF (switchRows s) =
      [true,true,true,false,true,true,true] ++ s ::
      [true,false,false,true,true,true,false,true,true,true,true,true,false,false] := by
  cases s <;> rfl

lemma switch_cost (s : Bool) : (encCNF (switchRows s)).length = 22 := by
  rw [switch_code]
  rfl

def switched (F G : CNF ℕ) (s : Bool) := F ++ (switchRows s ++ G)

lemma switched_eq (x : BitString L) (s : Bool) (he : List.ofFn x = encCNF (switched F G s)) :
    List.ofFn x = (encCNF F ++ [true,true,true,false,true,true,true]) ++
      s :: ([true,false,false,true,true,true,false,true,true,true,true,true,false,false] ++ encCNF G) := by
  rw [he,switched,concat,concat,switch_code,List.append_assoc,List.append_assoc]
  rfl

lemma outside_switch {x y : BitString L} {s t : Bool} (hx : List.ofFn x = encCNF (switched F G s))
    (hy : List.ofFn y = encCNF (switched F G t))
    (i : Fin L) (hi : i.val ≠ (encCNF F).length + 7) : x i = y i := by
  let l := encCNF F ++ [true,true,true,false,true,true,true]
  let r := [true,false,false,true,true,true,false,true,true,true,true,true,false,false] ++ encCNF G
  have hp : i.val ≠ l.length := by simpa [l] using hi
  have he : (l ++ s::r)[i.val]? = (l ++ t::r)[i.val]? := by
    rcases lt_or_gt_of_ne hp with hh|hh
    · rw [List.getElem?_append_left hh,List.getElem?_append_left hh]
    rw [List.getElem?_append_right hh.le,List.getElem?_append_right hh.le,
      show i.val-l.length = (i.val-l.length-1)+1 by omega]
    rfl
  apply Option.some.inj
  have h (z : BitString L) : some (z i) = (List.ofFn z)[i.val]? := by
    simp [i.isLt]
  rw [h x,h y,switched_eq _ _ hx,switched_eq _ _ hy]
  exact he

def Sunny (F : CNF ℕ) := Units F ∧ F.eval (fun _ => true) = true

lemma sunny (a m : ℕ) (z : Label k d) : Sunny (assembly a m z) := by
  refine ⟨(assembly_positive a m z).1,?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c hc
  rcases row_mem.mp hc with (⟨_,rfl|rfl⟩|rfl)|hm
  · simp
  · simp
  · simp
  simp only [padding,List.mem_append,List.mem_replicate] at hm
  rcases hm with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp

lemma switched_valid {s : Bool} {x : BitString L} (hf : Sunny F) (hg : Sunny G)
    (hx : List.ofFn x = encCNF (switched F G s)) :
    Valid x ∧ Prefix.sat.language.slice L x = s := by
  constructor
  · refine ⟨_,hx,fun c hc => ?_⟩
    simp only [switched,List.mem_append] at hc
    rcases hc with h|h|h
    · exact hf.1 _ h
    · simp [switchRows] at h
      rcases h with rfl|rfl <;> rfl
    exact hg.1 _ h
  rw [Bool.eq_iff_iff,exact_sat hx]
  constructor
  · rintro ⟨τ,hτ⟩
    rw [switched,CNF.eval_append,CNF.eval_append,Bool.and_eq_true_iff,
      Bool.and_eq_true_iff] at hτ
    have hs := hτ.2.1
    cases s <;> cases h : τ 0 <;> simp [switchRows,h] at hs ⊢
  rintro rfl
  refine ⟨fun _ => true,?_⟩
  rw [switched,CNF.eval_append,CNF.eval_append,hf.2,hg.2]
  simp [switchRows]

lemma switched_vars {s : Bool} {x : BitString L}
    (hx : List.ofFn x = encCNF (switched F G s)) (v : ℕ) :
    v ∈ SatRobust.support x ↔ v ∈ F.vars ∨ v = 0 ∨ v ∈ G.vars := by
  rw [SatRobust.support,hx,cnfDecoder.decode_enc,Set.mem_ofPred]
  simp only [CNF.mem_vars,switched,List.mem_append,switchRows,List.mem_cons]
  aesop

lemma switched_error (hf : Sunny F) (hg : Sunny G)
    (hc : L = (encCNF F).length + 22 + (encCNF G).length)
    (hu : ∀ i ∈ C.inputSupport, i.val ≠ (encCNF F).length + 7)
    (B : Interpretation σ Bool) :
    ∃ x ∈ wrong C B, ∀ v, v ∈ SatRobust.support x ↔ v ∈ F.vars ∨ v = 0 ∨ v ∈ G.vars := by
  have hw (s : Bool) : ∃ x : BitString L, List.ofFn x = encCNF (switched F G s) :=
    asBits _ (by
      rw [switched,concat,concat,List.length_append,List.length_append,switch_cost]
      omega)
  choose e he using hw
  have hh : ∃ s : Bool, C.eval B (e s) 0 ≠ s := by
    by_contra! heq
    have hv : C.eval B (e true) = C.eval B (e false) :=
      C.dependsOn_eval B fun i hi => outside_switch (he _) (he _) _ (hu i hi)
    have hm := congrFun hv 0
    rw [heq,heq] at hm
    contradiction
  obtain ⟨s,hs⟩ := hh
  obtain ⟨hx,ht⟩ := switched_valid hf hg (he s)
  exact ⟨e s,mem_filter.mpr ⟨mem_univ _,hx,by rw [ht];exact hs⟩,switched_vars (he s)⟩

lemma missing_sign (hf : C.FanInAtMost 2) (h : C.size + 2*n + 24 ≤ L) :
    ∃ P Q : ℕ, n ≤ P ∧ n ≤ Q ∧ L = P+22+Q ∧ ∀ i ∈ C.inputSupport, i.val ≠ P+7 := by
  have hs : C.inputSupport.card ≤ 1+C.size := by
    simpa using C.card_inputSupport_le_size hf
  have hm : ¬ Icc (n+7) (L-n-15) ⊆ C.inputSupport.image Fin.val := by
    intro hi
    have hc := (card_le_card hi).trans card_image_le
    rw [Nat.card_Icc] at hc
    omega
  obtain ⟨j,hj,he⟩ := not_subset.mp hm
  rw [mem_Icc] at hj
  refine ⟨j-7,L-j-15,by omega,by omega,by omega,fun i hi he' => ?_⟩
  exact he (mem_image.mpr ⟨i,hi,by omega⟩)

end QGCT.Quantum.SatEntropy
