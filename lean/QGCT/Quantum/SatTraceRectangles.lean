module

public import QGCT.Quantum.SatTraceWidth

/-!
# Rigidity of accepting rectangles in the fixed SAT slice
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open Cslib.Encoding Cslib.Complexity Turing.MultiTapeTM
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

abbrev Block (n k : ℕ) := Finset (Wire n k)

variable {S T U : Block n k} {s t : Signs n k}
    {x y : BitString n} {I : Type}

def agree (S : Block n k) (s t : Signs n k) := ∀ w ∈ S, s w = t w

def mix (S : Block n k) (s t : Signs n k) : Signs n k :=
  fun w => if w ∈ S then s w else t w

lemma mix_left (S : Block n k) (s t : Signs n k) :
    agree S (mix S s t) s :=
  fun _ h => ite_eq_left h

lemma mix_right (S : Block n k) (s t : Signs n k) :
    agree Sᶜ (mix S s t) t :=
  fun _ h => ite_eq_right (mem_compl.mp h)

def primary (S : Block n k) : Finset (Fin n) :=
  univ.filter fun i => Wire.input i ∈ S

@[simp] lemma mem_primary {i : Fin n} :
    i ∈ primary S ↔ Wire.input i ∈ S := by simp [primary]

@[simp] lemma primary_compl (S : Block n k) :
    primary Sᶜ = (primary S)ᶜ := by ext; simp

@[simp] lemma primary_univ : primary (univ : Block n k) = univ := by ext; simp

def mass (S : Block n k) := (primary S).card

lemma mass_compl (S : Block n k) : mass Sᶜ = n - mass S := by
  rw [mass,primary_compl,card_compl,Fintype.card_fin]
  rfl

def Balanced (d : ℕ) (S : Block n k) := d ≤ mass S ∧ d ≤ mass Sᶜ

def Accepts (p : Program signature n k) (s : Signs n k) :=
  Prefix.sat.language.slice (width p) (word p s) = true

@[simp] lemma accepts_trace (p : Program signature n k) (x : BitString n) :
    Accepts p (trace p x) := (slice_iff p _).mpr ⟨x,rfl⟩

/-- On the trace subcube these are the accepted rectangles for the partition S. -/
def Rectangle (p : Program signature n k) (S : Block n k) (X : Finset (BitString n)) :=
  ∀ x ∈ X, ∀ y ∈ X, Accepts p (mix S (trace p x) (trace p y))

variable {X : Finset (BitString n)}

/-- One side of every accepting rectangle must be constant. Which side can
vary is determined by the partition alone. -/
theorem rigid (h : Overlap p) (S : Block n k) :
    ∃ T, (T = S ∨ T = Sᶜ) ∧ ∀ x y, Accepts p (mix S (trace p x) (trace p y)) →
      agree T (trace p x) (trace p y) := by
  rcases (overlap_iff p).mp h S with e|e
  · refine ⟨Sᶜ,.inr rfl,?_⟩
    intro x y hxy
    obtain ⟨z,hz⟩ := (slice_iff p _).mp hxy
    have hx : z = x := e z x (by change agree _ (trace p z) _;rw [hz];exact mix_left _ _ _)
    rw [hx] at hz
    exact (show agree Sᶜ _ _ from by rw [hz];exact mix_right _ _ _)
  refine ⟨S,.inl rfl,?_⟩
  intro x y hxy
  obtain ⟨z,hz⟩ := (slice_iff p _).mp hxy
  have hy : z = y := e z y (by change agree _ (trace p z) _;rw [hz];exact mix_right _ _ _)
  rw [hy] at hz
  exact fun w hw => ((congrFun hz w).trans (mix_left _ _ _ w hw)).symm

lemma fixed_bound (h : ∀ x ∈ X, ∀ y ∈ X, agree T (trace p x) (trace p y)) :
    X.card ≤ 2^(n-mass T) := by
  let F : ↥X → (↥(primary T)ᶜ → Bool) := fun x i => x.val i
  have hi : Function.Injective F := by
    intro x y he
    apply Subtype.ext
    funext i
    by_cases ht : i ∈ primary T
    · exact h _ x.property _ y.property _ (mem_primary.mp ht)
    exact congrFun he ⟨i,mem_compl.mpr ht⟩
  have hf := Fintype.card_le_of_injective F hi
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    card_compl,Fintype.card_fin] at hf
  exact hf

theorem rectangle_bound (h : Overlap p) (b : Balanced d S) (hr : Rectangle p S X) :
    X.card ≤ 2^(n-d) := by
  obtain ⟨T,hT,he⟩ := rigid h S
  have ht : d ≤ mass T := hT.elim (fun e => e.symm ▸ b.1) (fun e => e.symm ▸ b.2)
  exact (fixed_bound (T:=T) (p:=p) (X:=X) fun x hx y hy => he x y (hr x hx y hy)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left ht n))

lemma words : Fintype.card (BitString n) = 2^n := by
  change Fintype.card (Fin n → Bool) = _
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

/-- Rectangles in the same cover can use entirely different balanced partitions. -/
theorem cover_bound (h : Overlap p) (hd : d ≤ n) (J : Finset I)
    (cover : I → Finset (BitString n))
    (hr : ∀ j ∈ J, ∃ S, Balanced d S ∧ Rectangle p S (cover j))
    (hc : ∀ x, ∃ j ∈ J, x ∈ cover j) :
    2^d ≤ J.card := by
  apply le_of_mul_le_mul_right _ (show 0 < 2^(n-d) by positivity)
  rw [← pow_add,Nat.add_sub_cancel' hd,← words,← card_univ]
  have hs : univ ⊆ J.biUnion cover := fun x _ => mem_biUnion.mpr (hc x)
  refine ((card_le_card hs).trans card_biUnion_le).trans ?_
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,b,r⟩ := hr i hi
  exact rectangle_bound h b r

end QGCT.Quantum.SatTrace
