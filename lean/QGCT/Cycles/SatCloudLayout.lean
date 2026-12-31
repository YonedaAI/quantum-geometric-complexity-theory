module

public import QGCT.Cycles.SatCloudPanel

/-!
# Restriction of raw-coordinate observations to the canonical parity panel
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}

def Unary {A : Type*} (F : BitString k → A) :=
  ∃ j : Fin k, ∀ u v, u j = v j → F u = F v

def Layout (F : BitString k → Word) :=
  ∀ p : ℕ, Unary (fun u => (F u)[p]?)

theorem constant_layout (a : Word) (k : ℕ) :
    Layout (fun _ : BitString (k+1) => a) :=
  fun _ => ⟨0,fun _ _ _ => rfl⟩

theorem append_layout {F G : BitString k → Word} (hF : Layout F) (hG : Layout G)
    (hh : ∀ u, (F u).length = n) : Layout (fun u => F u ++ G u) := by
  intro p
  by_cases hp : p < n
  · obtain ⟨i,hi⟩ := hF p
    refine ⟨i,fun u v hu => ?_⟩
    dsimp only
    rw [List.getElem?_append_left (by rwa [hh]),List.getElem?_append_left (by rwa [hh])]
    exact hi _ _ hu
  obtain ⟨i,hi⟩ := hG (p-n)
  refine ⟨i,fun u v hu => ?_⟩
  dsimp only
  rw [List.getElem?_append_right (by rw [hh];omega),
    List.getElem?_append_right (by rw [hh];omega),hh,hh]
  exact hi _ _ hu

theorem series_layout {m : ℕ} (F : BitString (k+1) → Fin d → CNF ℕ)
    (h : ∀ i, Unary (fun u => F u i))
    (hl : ∀ u i, (encCNF (F u i)).length = m) :
    Layout (fun u => encCNF (series (F u))) := by
  induction d with
  | zero => simpa only [series,List.ofFn_zero,List.flatten_nil] using
      constant_layout (encCNF []) k
  | succ d ih =>
    have he (u : BitString (k+1)) : encCNF (series (F u)) =
        encCNF (F u 0) ++ encCNF (series fun i => F u i.succ) := by
      rw [← concat]
      simp [series,List.ofFn_succ]
    simp only [he]
    have hh : Layout (fun u => encCNF (F u 0)) := by
      obtain ⟨j,hj⟩ := h 0
      exact fun p => ⟨j,fun u v hu => congrArg (fun C => (encCNF C)[p]?) (hj u v hu)⟩
    exact append_layout hh (ih (fun u i => F u i.succ) (fun i => h i.succ)
      (fun u i => hl u i.succ)) (fun u => hl u 0)

def varying (k p q : ℕ) (v : BitString r) (u : BitString (k+1)) :=
  panel p q (fun _ => true) (Fin.append u v)

theorem varying_layout (k p q : ℕ) (v : BitString r) :
    Layout (varying k p q v) := by
  let x : BitString (k+1+r) := fun _ => true
  let A := encCNF (chain x) ++ encCNF (filler p q)
  change Layout (fun u => A ++ encCNF (entries (Fin.append u v)))
  refine append_layout (constant_layout A k) ?_ (n := A.length) (fun _ => rfl)
  unfold entries
  apply series_layout (m := unitSize (k+1+r))
  · intro i
    cases i using Fin.addCases with
    | left i =>
      refine ⟨i,fun u z h => ?_⟩
      simp only [Fin.append_left,h]
    | right i =>
      exact ⟨0,fun u z _ => by simp only [Fin.append_right]⟩
  intro u i
  rw [atom_length,data_length]
  rfl

theorem varying_length (k p q : ℕ) (v : BitString r) (u : BitString (k+1)) :
    (varying k p q v u).length = length (k+1+r) p q := panel_length ..

theorem varying_truth (k p q : ℕ) (v : BitString r) (u : BitString (k+1)) :
    varying k p q v u ∈ sat.language ↔ (bitParity u ^^ bitParity v) = true := by
  rw [varying,parity_truth,parity_append]

def Reads (n k : ℕ) (g : Word → ℝ) :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧
    ∀ x y : Word, x.length = n → y.length = n →
      (∀ i ∈ S, x[i.val]? = y[i.val]?) → g x = g y

theorem Reads.missed {g : Word → ℝ} (hg : Reads n k g)
    {F : BitString (k+1) → Word} (hF : Layout F) (hl : ∀ u, (F u).length = n) :
    ∃ j : Fin (k+1), ∀ u, g (F (flip j u)) = g (F u) := by
  obtain ⟨S,hs,h⟩ := hg
  choose a ha using hF
  have hsmall : (S.image (fun i => a i.val)).card < (univ : Finset (Fin (k+1))).card := by
    rw [card_univ,Fintype.card_fin]
    exact card_image_le.trans_lt (Nat.lt_succ_of_le hs)
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card hsmall
  refine ⟨j,fun u => h _ _ (hl _) (hl _) (fun i hi => ha i.val _ _ ?_)⟩
  exact ite_eq_right (fun he => hj (mem_image.mpr ⟨_,hi,he⟩))

end CloudGeometry

end QGCT.Cycles
