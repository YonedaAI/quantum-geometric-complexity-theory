module

public import QGCT.Quantum.PromisedCorrect

/-!
# Eliminating the guard overhead from the binary budget
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Promised

variable {n s : ℕ} {C : Circuit signature n 1} {H : Finset (Fin C.size)}
  {z x : BitString n} {T : Finset (Fin n)} {g : Fin C.size}
  {P : BitString n → Prop}

namespace Plan

variable (D : Plan C H z T)

lemma first (hx : Scope.Fixed x z (D.pins g)) (i : Fin 18) (hi : i.val ≤ 10) :
    D.value x (ref g i) = true := by
  have hc (i : Fin 18) (h : i.val < 6) : D.value x (ref g i) = true :=
    (D.check_bits _ _ _ h).trans ((D.all_iff x g).mpr hx _)
  have h6 := (D.line6 x g).trans (congrArg₂ Bool.and (hc 0 (by decide)) (hc 1 (by decide)))
  have h7 := (D.line7 x g).trans (congrArg₂ Bool.and (hc 2 (by decide)) (hc 3 (by decide)))
  have h8 := (D.line8 x g).trans (congrArg₂ Bool.and (hc 4 (by decide)) (hc 5 (by decide)))
  have h9 := (D.line9 x g).trans (congrArg₂ Bool.and h6 h7)
  by_cases hh : i.val < 6
  · exact hc i hh
  have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  exact (D.on_iff _ _).mpr hx

lemma fixed (hx : Scope.Fixed x z (D.pins g)) (i : Fin 18) (hi : i.val ≤ 15) :
    D.value x (ref g i) =
      (if i.val ≤ 10 then true else if i = 14 then
       interpretation (C.program.lines g).op (fun _ => false) else false) := by
  by_cases hl : i.val ≤ 10
  · rw [ite_eq_left hl]
    exact D.first hx i hl
  have h11 : D.value x (ref g 11) = false :=
    (D.complement x g).trans (congrArg Bool.not ((D.on_iff x g).mpr hx))
  have ho (a) : D.value x (ref g (operand a)) = false := by
    rw [operand_value,h11,Bool.false_and]
  have : i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact h11
  · exact ho 0
  · exact ho 1
  · rw [actual,h11];rfl
  rw [retained,h11];rfl

def reserved (H : Finset (Fin C.size)) := H.image fun g => loc g 17

lemma simple (t : Fin (C.size*18)) (ht : t ∉ reserved H) :
    Localize.Simple D.circuit z T t := by
  obtain ⟨⟨g,i⟩,rfl⟩ := finProdFinEquiv.surjective t
  refine ⟨_,D.sub g,D.small g,?_⟩
  by_cases hi : i.val ≤ 15
  · exact Or.inl ⟨_,fun _ h => D.fixed h i hi⟩
  have he (x : BitString n) (hx : Scope.Fixed x z (D.pins g)) :
      D.value x (ref g i) = targetValue (D.value x ∘ transfer) (D.target g) := by
    rcases show i = 16 ∨ i = 17 by omega with rfl|rfl
    · rw [D.substitute,(D.on_iff _ _).mpr hx,Bool.true_and]
    exact D.active hx (fun hg => ht (mem_image_of_mem (fun g => loc g 17) hg))
  cases hu : D.target g with
  | inl b =>
    refine Or.inl ⟨b,fun x h => (he x h).trans ?_⟩
    rw [hu];rfl
  | inr w =>
    refine Or.inr ⟨transfer w,prior (D.legal g w hu) i,fun x h => (he x h).trans ?_⟩
    rw [hu];rfl

open Classical in
theorem chart (o : Fin C.size) (ho : C.outputs 0 = .gate o) (E : Finset (Fin n)) :
    ∃ L : Guard.Chart D.circuit E, L.Bound 6 ∧ L.active = E \ T ∧
      L.binary.card ≤ (H.filter (Binary C)).card := by
  have he : D.circuit.outputs 0 = .gate (loc o 17) := by
    change transfer (C.outputs 0) = _
    rw [ho];rfl
  obtain ⟨L,hL,ha,hb⟩ := Localize.to_chart_tight (C:=D.circuit) D.simple _ he E
  refine ⟨L,hL,ha,le_trans (card_le_card ?_) (card_image_le (f:=fun g => loc g 17))⟩
  intro t ht
  obtain ⟨hh,hb⟩ := hb t ht
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hh
  apply mem_image_of_mem
  refine mem_filter.mpr ⟨hg,?_⟩
  change 2 ≤ signature.Arity (D.program.lines (loc g 17)).op at hb
  rw [program_block] at hb
  change 2 ≤ signature.Arity (last H g).op at hb
  rw [last,ite_eq_left hg] at hb
  exact hb

end Plan

end QGCT.Quantum.Promised
