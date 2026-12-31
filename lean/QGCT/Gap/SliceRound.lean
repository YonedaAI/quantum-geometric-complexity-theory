module

public import QGCT.Gap.Slices

/-!
# Charging arbitrary gate labels in one parallel round

A separate instruction is chosen for each slice. All instructions with
the same label can be packed into one gate. Constants are kept in the
pool throughout, so a round needs at most three gates and five operand
recombinations, regardless of the number of slices.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {ι : Type*} {m n s b δ : ℕ} {p : Pool m → ℕ} {φ : ι → BitString n → BitString m}
  {S : Pool m}

structure Instruction (n : ℕ) where
  op : Op
  args : Fin (signature.Arity op) → BooleanFunction n

def Instruction.result (q : Instruction n) := applyGate q.op q.args
def Instruction.Enabled (q : Instruction n) (U : Pool n) := ∀ j, q.args j ∈ U

theorem Instruction.Enabled.mono {q : Instruction n} {U V : Pool n}
    (h : q.Enabled U) (hs : U ⊆ V) : q.Enabled V := fun j => hs (h j)

theorem predecessor (U : Pool n) (hu : poolCost U ≤ s+1) :
    ∃ (V : Pool n) (q : Instruction n), poolCost V ≤ s ∧ q.Enabled V ∧
      U ⊆ insert q.result V := by
  by_cases h : poolCost U ≤ s
  · let q : Instruction n := ⟨.const false,fun i => Fin.elim0 i⟩
    exact ⟨U,q,h,fun i => Fin.elim0 i,Set.subset_insert _ _⟩
  have hc : ∃ c : Program signature n (s+1), U ⊆ available interpretation c := by
    rw [show s+1 = poolCost U by omega]
    exact poolCost_spec U
  obtain ⟨c,ht⟩ := hc
  cases c with
  | gate c line =>
    let V := available interpretation c
    let q : Instruction n := ⟨line.op,fun i => c.wireFunction interpretation (line.wires i)⟩
    refine ⟨V,q,poolCost_le c Set.Subset.rfl,fun i => ⟨line.wires i,rfl⟩,ht.trans ?_⟩
    rintro _ ⟨w,rfl⟩
    cases w with
    | input i => exact Set.mem_insert_of_mem _ ⟨.input i,rfl⟩
    | gate i =>
      induction i using Fin.lastCases with
      | last =>
        apply Set.mem_insert_iff.mpr
        left
        rw [Program.wireFunction_gate,Program.gateFunction_gate_last]
        rfl
      | cast j =>
        apply Set.mem_insert_of_mem
        exact ⟨.gate j,by rw [Program.wireFunction_gate,Program.wireFunction_gate,
          Program.gateFunction_gate_castSucc]⟩

def HasConstants (S : Pool m) : Prop := ∀ z : Bool, (fun _ => z) ∈ S

theorem HasConstants.mono {T : Pool m} (h : HasConstants S) (hs : S ⊆ T) : HasConstants T :=
  fun z => hs (h z)

theorem HasConstants.slice (h : HasConstants S) (φ : ι → BitString n → BitString m)
    (i : ι) (z : Bool) : (fun _ => z) ∈ Slices.slice φ i S := ⟨_,h z,rfl⟩

theorem GateBudget.constants (h : GateBudget p b) :
    ∃ S, inputs m ⊆ S ∧ HasConstants S ∧ p S ≤ 2*b := by
  let T : Pool m := insert (fun _ => false) (inputs m)
  let U : Pool m := insert (fun _ => true) T
  have ht : p T ≤ p (inputs m) + b :=
    h.step _ (.const false) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have hu : p U ≤ p T + b :=
    h.step _ (.const true) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  rw [h.free] at ht
  refine ⟨U,(Set.subset_insert _ _).trans (Set.subset_insert _ _),?_,by omega⟩
  intro z
  cases z <;> simp [U,T]

theorem Instruction.align (q : Instruction n) (o : Op) {U : Pool n} (hq : q.Enabled U)
    (hf : (fun _ => false) ∈ U) :
    ∃ v : Fin (signature.Arity o) → BooleanFunction n, (∀ j, v j ∈ U) ∧
      (q.op = o → applyGate o v = q.result) := by
  by_cases he : q.op = o
  · subst o
    exact ⟨q.args,hq,fun _ => rfl⟩
  exact ⟨fun _ _ => false,fun _ => hf,fun h => (he h).elim⟩

theorem LocalBound.label (h : LocalBound φ p δ) (hp : GateBudget p b)
    (hi : Independent φ) (hc : HasConstants S) (q : ι → Instruction n)
    (hq : ∀ i, (q i).Enabled (slice φ i S)) (o : Op) :
    ∃ T, S ⊆ T ∧ p T ≤ p S + signature.Arity o * δ + b ∧
      ∀ i, (q i).op = o → (q i).result ∈ slice φ i T := by
  choose v hv he using fun i => (q i).align o (hq i) (hc.slice φ i false)
  choose x hx using fun j => hi.pack (fun i => v i j)
  have hs (j) : Seen φ S (x j) := fun i => by rw [hx]; exact hv i j
  refine ⟨_,(Set.subset_union_left.trans (Set.subset_insert _ _)),h.execute hp o x hs,?_⟩
  intro i ho
  refine ⟨applyGate o x,Set.mem_insert _ _,?_⟩
  rw [← he i ho]
  funext s
  change interpretation o (fun j => (x j ∘ φ i) s) = interpretation o (fun j => v i j s)
  simp only [hx]

theorem LocalBound.round (h : LocalBound φ p δ) (hp : GateBudget p b)
    (hi : Independent φ) (hc : HasConstants S) (q : ι → Instruction n)
    (hq : ∀ i, (q i).Enabled (slice φ i S)) :
    ∃ T, S ⊆ T ∧ p T ≤ p S + 5*δ + 3*b ∧ ∀ i, (q i).result ∈ slice φ i T := by
  obtain ⟨X,hx,h₁,h₁'⟩ := h.label hp hi hc q hq .not
  obtain ⟨Y,hy,h₂,h₂'⟩ := h.label hp hi (hc.mono hx) q
    (fun i => (hq i).mono (slice_mono φ i hx)) .and
  obtain ⟨Z,hz,h₃,h₃'⟩ := h.label hp hi (hc.mono (hx.trans hy)) q
    (fun i => (hq i).mono (slice_mono φ i (hx.trans hy))) .or
  have hs := hx.trans (hy.trans hz)
  refine ⟨Z,hs,?_,fun i => ?_⟩
  · change p X ≤ p S + 1*δ + b at h₁
    change p Y ≤ p X + 2*δ + b at h₂
    change p Z ≤ p Y + 2*δ + b at h₃
    omega
  cases ho : (q i).op with
  | not => exact slice_mono φ i (hy.trans hz) (h₁' i ho)
  | and => exact slice_mono φ i hz (h₂' i ho)
  | or => exact h₃' i ho
  | const z =>
    have he : (q i).result = fun _ => z := by
      generalize q i = t at ho ⊢
      cases t with
      | mk o v =>
        change o = _ at ho
        subst o
        rfl
    rw [he]
    exact (hc.mono hs).slice φ i z

end QGCT.Gap.Slices
