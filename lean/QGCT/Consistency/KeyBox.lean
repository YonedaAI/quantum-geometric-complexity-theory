module

public import QGCT.Consistency.Cyclic

/-!
# A deletion family preserving the last literal in every clause

Each ternary clause can be left in place, or lose its first or
second literal. This gives exactly three choices independently
at each ternary position. Every member has the same unit-clause
key and the same fixed width of variable names.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Faces

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

open Cslib.Complexity.UniformDiagonalization QGCT.Consistency.Benchmark

variable {A B C : Clause ℕ} {φ ψ ρ s t : Formula} {u v w : Term} {τ : ℕ → Bool}


theorem key_choices (h : Block n C) :
    ∃ U : Finset (Clause ℕ), U.card = 3^(C.length-2) ∧ C ∈ U ∧
      ∀ B ∈ U, B.Sublist C ∧ 2 ≤ B.length ∧ tip B = tip C := by
  by_cases hh : C.length = 2
  · exact ⟨{C},by simp [hh],mem_singleton_self _,fun B hb => by
      rw [mem_singleton.mp hb]; exact ⟨List.Sublist.refl _,hh.ge,rfl⟩⟩
  obtain ⟨u,v,w,rfl⟩ := Width.three (show C.length = 3 by have := h.1; have := h.2.1; omega)
  have hn := h.2.2.1
  have hv : v ≠ u := fun he => by simp [he] at hn
  refine ⟨{[u,v,w],[v,w],[u,w]},by simp [hv],by simp,?_⟩
  intro D hd
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl
  · exact ⟨List.Sublist.refl _,by simp,rfl⟩
  · exact ⟨(List.Sublist.refl _).cons _,le_rfl,rfl⟩
  exact ⟨((List.Sublist.refl _).cons _).cons_cons _,le_rfl,rfl⟩

theorem key_box (h : Mixed n φ) :
    ∃ S : Finset Formula, S.card = 3^degree φ ∧ φ ∈ S ∧
      ∀ ψ ∈ S, Trim ψ φ ∧ listKey ψ = listKey φ := by
  induction φ with
  | nil =>
    exact ⟨{[]},by simp [degree],by simp,fun _ he => by rw [mem_singleton.mp he]; exact ⟨.nil,rfl⟩⟩
  | cons C φ ih =>
    obtain ⟨S,hs,hφ,hh⟩ := ih h.tail
    obtain ⟨U,hu,hc,hv⟩ := key_choices h.head
    let cons (z : Clause ℕ × Formula) := z.1 :: z.2
    have hi : Function.Injective cons := fun _ _ he =>
      Prod.ext (List.cons.inj he).1 (List.cons.inj he).2
    refine ⟨(U ×ˢ S).image cons,?_,mem_image.mpr ⟨(C,φ),mem_product.mpr ⟨hc,hφ⟩,rfl⟩,?_⟩
    · rw [card_image_of_injective _ hi,card_product,hu,hs,degree,pow_add]
    intro ρ hρ
    obtain ⟨⟨B,ψ⟩,hz,rfl⟩ := mem_image.mp hρ
    obtain ⟨hb,hψ⟩ := mem_product.mp hz
    obtain ⟨h₁,h₂,h₃⟩ := hv B hb
    obtain ⟨h₄,h₅⟩ := hh ψ hψ
    refine ⟨.cons ⟨h₁,h₂⟩ h₄,?_⟩
    simp only [cons,listKey,List.map_cons,h₃] at h₅ ⊢
    rw [h₅]

theorem Key.eq (H : Key τ φ) (he : listKey ψ = listKey φ) : Key τ ψ := by
  intro B hb
  have hm : tip B ∈ listKey ψ := List.mem_map_of_mem hb
  rw [he] at hm
  obtain ⟨C,hc,hv⟩ := List.mem_map.mp hm
  rw [← hv]
  exact H _ hc

structure Missing (F : Set Word) (n : ℕ) (φ : Formula) (τ : ℕ → Bool) : Prop where
  mixed : Mixed n φ
  key : Key τ φ
  omitted : encCNF φ ∉ F
  accept : ∀ ψ, Trim ψ φ → ψ ≠ φ → listKey ψ = listKey φ → encCNF ψ ∈ F

theorem key_minimal (h : Mixed n φ) (he : encCNF φ ∉ F) (hk : Key τ φ) :
    ∃ ψ, Missing F n ψ τ := by
  have hex : ∃ d, ∃ ψ, Mixed n ψ ∧ encCNF ψ ∉ F ∧ Key τ ψ ∧ degree ψ = d :=
    ⟨_,φ,h,he,hk,rfl⟩
  obtain ⟨ψ,hψ,hw,hu,hd⟩ := Nat.find_spec hex
  refine ⟨ψ,hψ,hu,hw,?_⟩
  intro ρ hr hl hh
  by_contra hn
  exact (hr.shorter hψ hl).not_ge (hd.trans_le
    (Nat.find_min' hex ⟨ρ,(hr.properties hψ).1,hn,hu.eq hh,rfl⟩))

theorem Missing.positive (H : Missing F n φ τ) (hf : Width.Calibrated F) : 0 < degree φ :=
  Nat.pos_of_ne_zero (fun h => H.omitted ((hf _ (H.mixed.binary h)).mpr H.key.sat))

theorem Missing.pair (H : Missing F n (s ++ [u,v,w]::t) τ) :
    encCNF (s ++ [v,w]::t) ∈ F ∧ encCNF (s ++ [u,w]::t) ∈ F := by
  have hv (B : Clause ℕ) (he : B.Sublist [u,v,w]) (hl : B.length = 2)
      (ht : tip B = tip [u,v,w]) : encCNF (s ++ B::t) ∈ F := by
    refine H.accept _ (H.mixed.erase he hl.ge) ?_ (by simp [listKey,ht])
    intro hh
    have hm := (List.cons.inj (List.append_cancel_left hh)).1
    simp [hm] at hl
  exact ⟨hv _ ((List.Sublist.refl _).cons _) rfl rfl,
    hv _ (((List.Sublist.refl _).cons _).cons_cons _) rfl rfl⟩

end QGCT.Consistency.Faces
