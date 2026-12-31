module

public import QGCT.Gap.Hitting
public import QGCT.Masking.EvaluationCircuit

/-!
# Small universal families of Boolean samples

Use one output bit of the project's degree-bounded evaluation circuits.
For every compatible d-row request, a 2^(−d) fraction or more of
coefficient vectors works. A single family therefore suffices for all
choices of rows and labels. The proof also permits repeated rows.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open QGCT.Masking

variable {n d : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]

abbrev Request (n d : ℕ) := (Fin d → BitString n) × BitString d

def specified (q : Request n d) : BooleanFunction n :=
  if h : ∃ g : BooleanFunction n, g ∘ q.1 = q.2 then h.choose else fun _ => false

theorem specified_exact (f : BooleanFunction n) (x : Fin d → BitString n) :
    specified (x,f ∘ x) ∘ x = f ∘ x := by
  have h : ∃ g : BooleanFunction n, g ∘ x = f ∘ x := ⟨f,rfl⟩
  rw [specified,dite_eq_left h]
  exact h.choose_spec

theorem request_card (n d : ℕ) : Fintype.card (Request n d) = 2^(d*(n+1)) := by
  simp only [Request,BitString,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,← pow_mul,← pow_add]
  congr 1
  ring

def librarySize (n d : ℕ) := 2^d * (d*(n+1)+1)

variable (B : BinaryBasis n K) (j : Fin n)

def reading (z : Fin d → K) : BooleanFunction n :=
  fun x => coord B j (evaluate z (encode B x))

theorem reading_add (z w : Fin d → K) (x : BitString n) :
    reading B j (z+w) x = (reading B j z x ^^ reading B j w x) := by
  change coord B j (evaluate (fun i => z i + w i) _) = _
  rw [evaluate_add,coord_add]
  rfl

theorem exact_sample (f : BooleanFunction n) (x : Fin d → BitString n) :
    ∃ z : Fin d → K, reading B j z ∘ x = f ∘ x := by
  obtain ⟨z,hz⟩ := exists_evaluate_eq (fun i => encode B (x i)) (le_refl d)
    (fun y => setCoord B j (f ((encode B).symm y)))
  refine ⟨z,funext fun i => ?_⟩
  simp [reading,hz]

def Fits (q : Request n d) (z : Fin d → K) : Prop :=
  reading B j z ∘ q.1 = specified q ∘ q.1

theorem fits_dense [Fintype K] (d : ℕ) : Dense (Fits B j (d := d)) (2^d) := by
  intro q
  obtain ⟨target,ht⟩ := exact_sample B j (specified q) q.1
  let obs := fun z : Fin d → K => reading B j z ∘ q.1
  let good := univ.filter (Fits B j q)
  let rep := Function.invFun obs
  have hm (z : Fin d → K) : obs (rep (obs z)) = obs z := Function.invFun_eq ⟨z,rfl⟩
  let shift := fun z : Fin d → K => target + (z + rep (obs z))
  have hg (z : Fin d → K) : shift z ∈ good := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    unfold Fits
    rw [← ht]
    funext i
    have he := congrFun (hm z) i
    change reading B j (rep (obs z)) (q.1 i) = reading B j z (q.1 i) at he
    simp [shift,reading_add,he]
  let embed := fun z : Fin d → K => (obs z,(⟨shift z,hg z⟩ : ↥good))
  have hinj : Function.Injective embed := by
    intro z w he
    have h₁ : obs z = obs w := congrArg Prod.fst he
    have h₂ : target + (z + rep (obs z)) = target + (w + rep (obs w)) :=
      congrArg (fun x => x.2.val) he
    rw [h₁] at h₂
    exact add_right_cancel (add_left_cancel h₂)
  have hh := Fintype.card_le_of_injective embed hinj
  rw [Fintype.card_prod,Fintype.card_coe] at hh
  simpa only [BitString,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using hh

theorem sample_library [Fintype K] (d : ℕ) :
    ∃ U : Finset (Fin d → K), U.card ≤ librarySize n d ∧
      ∀ (f : BooleanFunction n) (x : Fin d → BitString n),
        ∃ z ∈ U, reading B j z ∘ x = f ∘ x := by
  have hs : (univ : Finset (Request n d)).card < 2^(d*(n+1)+1) := by
    rw [card_univ,request_card,pow_succ]
    have hh : 0 < 2^(d*(n+1)) := by positivity
    omega
  obtain ⟨U,hu,ha⟩ := (fits_dense B j d).hit (by positivity) _ hs
  refine ⟨U,hu,fun f x => ?_⟩
  obtain ⟨z,hz,he⟩ := ha (x,f ∘ x) (mem_univ _)
  exact ⟨z,hz,he.trans (specified_exact f x)⟩

end QGCT.Gap.Slices
