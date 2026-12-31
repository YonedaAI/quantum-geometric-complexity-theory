module

public import QGCT.Uniform.Reserve

/-!
# A single detector with arbitrarily sparse testing lengths

The spacing bound is chosen before any language or verifier.
After finitely many exceptions depending on the EXP language, every
split at length n+1 is charged injectively to an index j with g(j) ≤ n.
There is no requirement that the available lengths be dense.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Turing.MultiTapeTM QGCT.Uniform.Search Cslib Cslib.Complexity Cslib.Encoding Filter
open scoped Classical

namespace QGCT.Uniform.Level

def Sparse (e : Pairs) (g : ℕ → ℕ) :=
  ∃ (a : ℕ → ℕ) (D : Set ℕ), Set.InjOn a D ∧ (∀ n ∈ D, g (a n) ≤ n) ∧
    ∀ L ∈ EXP encBits, ∀ᶠ n in atTop, n ∉ D → agree e L n

variable {g : ℕ → ℕ} {R : Request}

def due (g : ℕ → ℕ) (R : Request) (s : Stage) := g s.2 ≤ s.1 ∧ available R s

theorem assigned (hg : Computable g) (hR : ComputablePred R) :
    ∃ a : ℕ → ℕ, Computable a ∧ Tendsto a atTop atTop ∧
      Set.InjOn a {n | a n ≤ n} ∧ (∀ n, a n ≤ n → due g R (n,a n)) ∧
      (∀ j, (∃ᶠ n in atTop, available R (n,j)) → ∃ n, j ≤ n ∧ a n = j) := by
  have he : ComputablePred (due g R) := ForMathlib.ComputablePred.and
    (ComputablePred.nat_le (hg.comp Computable.snd) Computable.fst) (available_effective R hR)
  obtain ⟨a,ha,ht,hi,hp,hs⟩ := Priority.schedule _ he
  exact ⟨a,ha,ht,hi,hp,fun j hj => hs j
    ((hj.and_eventually (eventually_ge_atTop (g j))).mono fun _ hn => ⟨hn.2,hn.1⟩)⟩

theorem sparse_serves (hg : Computable g) (hR : ComputablePred R) :
    ∃ S : Quiet, Preserves S.pair ∧ Serves S.pair R ∧ Sparse S.pair g := by
  obtain ⟨F,hF,hE⟩ := recursivelyPresentable_EXP
  have hf := hF.computable_bool (computable_encProd computable_encUnary
    (show Computable encBits from Computable.id))
  obtain ⟨a,ha,ht,hi,hp,hs⟩ := assigned hg hR
  obtain ⟨f,he,h⟩ := chooseAt hf hR ha (fun n hn => (hp n hn).2)
  have hv := fun n => (h n).base_case
  let e := pairing hv
  have hl : Preserves e := values hv
  have hidle (L) (hL : L ∈ EXP encBits) : ∀ᶠ n in atTop, ¬a n ≤ n → agree e L n := by
    rw [hE] at hL
    obtain ⟨i,rfl⟩ := hL
    filter_upwards [eventually_gt_atTop i] with n hn
    intro hh
    have heq := ((h n).resolve_left (fun h => hh h.1)).2.2 i hn
    exact iff_of_eq (congrArg (· = true) heq)
  have hq (L) (hL : L ∈ P encBits) : ∀ᶠ n in atTop, agree e L n := by
    have hoff := hidle _ (P_subset_EXP hL)
    obtain ⟨k,rfl⟩ := exhaustive hL
    filter_upwards [hoff,ht.eventually (eventually_gt_atTop k)] with n hn hk
    by_cases ha' : a n ≤ n
    · exact ((h n).resolve_right (fun hx => ha'.not_gt hx.1)).2.1.2.2.2 k hk
    exact hn ha'
  have hb (j b) : j < Encodable.encode (e (j,b)) :=
    (show j < (e (j,b)).length by rw [hl j b]; omega).trans_le (Encodable.length_le_encode _)
  refine ⟨⟨e,hq,Computable.fst.comp he,Computable.snd.comp he,hb⟩,hl,?_,
    a,{n | a n ≤ n},hi,fun n hn => (hp n hn).1,hidle⟩
  intro i hi'
  rw [frequently_atTop]
  intro t
  let j := Nat.pair i t
  have hu : j.unpair.1 = i := by simp [j]
  have hav : ∃ᶠ n in atTop, available R (n,j) := by
    simpa only [available,fits,hu] using hi' j
  obtain ⟨n,hjn,han⟩ := hs j hav
  have hle : a n ≤ n := han.symm ▸ hjn
  have hr : R ((a n).unpair.1,f n) := ((h n).resolve_right
    (fun ht => hle.not_gt ht.1)).2.2
  rw [han,hu] at hr
  exact ⟨n,(Nat.right_le_pair _ _).trans hjn,hr⟩

theorem sparse_detector (hg : Computable g) : ∃ U : Detector, Sparse U.pair g := by
  obtain ⟨F,hF,he⟩ := recursivelyPresentable_EXP
  have hf := hF.computable_bool (computable_encProd computable_encUnary
    (show Computable encBits from Computable.id))
  let R : Request := fun z => F (z.1.unpair.1,z.2.1) = true ∧ F (z.1.unpair.2,z.2.2) = true
  have hR : ComputablePred R := by
    have hi : Computable (fun z : ℕ × Edge => z.1.unpair) :=
      Primrec.unpair.to_comp.comp Computable.fst
    exact ForMathlib.ComputablePred.and
      (ComputablePred.eq (hf.comp ((Computable.fst.comp hi).pair
        (Computable.fst.comp Computable.snd))) (Computable.const true))
      (ComputablePred.eq (hf.comp ((Computable.snd.comp hi).pair
        (Computable.snd.comp Computable.snd))) (Computable.const true))
  obtain ⟨S,hp,hs,hsp⟩ := sparse_serves hg hR
  refine ⟨⟨S,hp,?_⟩,hsp⟩
  intro A ha B hb hd hn
  rw [he] at ha hb
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  have hr := hs (Nat.pair i j)
  simp only [R,Nat.unpair_pair] at hr
  exact hr (recurrent hd hn)

end QGCT.Uniform.Level
