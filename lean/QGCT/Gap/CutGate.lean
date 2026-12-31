module

public import QGCT.Gap.CutCoverage

/-!
# Transport of operations under a restriction

Drop all constant images, even when the original basis charges
for constants. Charge each newly covered direction at any common
lower bound for the two binary gate weights.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {m n : ℕ} {ρ : BitString m → BitString n}
  {S T : Pool n} {f g h : BooleanFunction n} {i j : Fin n}

def project (ρ : BitString m → BitString n) (S : Pool n) : Pool m :=
  {u | ∃ f ∈ S, Live ρ f ∧ f ∘ ρ = u}

theorem projection (hf : f ∈ S) (hl : Live ρ f) : f ∘ ρ ∈ project ρ S :=
  ⟨f,hf,hl,rfl⟩

theorem project_mono (ρ : BitString m → BitString n) : Monotone (project ρ) := by
  rintro _ _ he _ ⟨f,hf,hu⟩
  exact ⟨f,he hf,hu⟩

theorem project_union (ρ : BitString m → BitString n) (S T : Pool n) :
    project ρ (S ∪ T) = project ρ S ∪ project ρ T := by
  apply Set.Subset.antisymm _
    (Set.union_subset (project_mono _ Set.subset_union_left)
      (project_mono _ Set.subset_union_right))
  rintro _ ⟨f,hf|hf,hu⟩
  · exact Or.inl ⟨f,hf,hu⟩
  exact Or.inr ⟨f,hf,hu⟩

theorem project_inputs (hρ : Simple ρ) : project ρ (inputs n) ⊆ inputs m := by
  rintro _ ⟨_,⟨i,rfl⟩,hi,rfl⟩
  obtain ⟨j,hj⟩ := hρ i hi
  exact ⟨j,(funext hj).symm⟩

@[simp] theorem project_empty (ρ : BitString m → BitString n) : project ρ ∅ = ∅ := by
  ext
  simp [project]

theorem project_singleton (hl : Live ρ f) : project ρ {f} = {f ∘ ρ} := by
  ext
  simp [project,hl,eq_comm]

theorem project_insert (hl : Live ρ f) (S : Pool n) :
    project ρ (insert f S) = insert (f ∘ ρ) (project ρ S) := by
  ext
  simp [project,hl,eq_comm]

theorem project_dead (hl : ¬Live ρ f) (S : Pool n) :
    project ρ (insert f S) = project ρ S := by
  ext
  simp [project,hl]

theorem dead (hl : ¬Live ρ f) : ∃ b, f ∘ ρ = fun _ => b := not_not.mp hl

theorem constant {a : Bool} (h : f ∘ ρ = fun _ => a) : ¬Live ρ f :=
  fun h' => h' ⟨a,h⟩

theorem live_binary (F : Bool → Bool → Bool) (hl : Live ρ (fun x => F (f x) (g x))) :
    Live ρ f ∨ Live ρ g := by
  by_contra! he
  obtain ⟨b,hb⟩ := dead he.1
  obtain ⟨c,hc⟩ := dead he.2
  apply hl
  refine ⟨F b c,funext fun x => ?_⟩
  exact congrArg₂ F (congrFun hb x) (congrFun hc x)

theorem live_neg (hl : Live ρ (fun x => !(f x))) : Live ρ f := by
  rintro ⟨b,hb⟩
  exact hl ⟨!b,funext fun x => congrArg Bool.not (congrFun hb x)⟩

theorem collapse (F : Bool → Bool → Bool)
    (hF : ∀ a, (∀ b, F a b = a) ∨ (∀ b, F a b = b))
    (lf : ¬Live ρ f) (hg : g ∈ S) (lh : Live ρ (fun x => F (f x) (g x))) :
    (fun x => F (f x) (g x)) ∘ ρ ∈ project ρ S := by
  obtain ⟨b,hb⟩ := dead lf
  rcases hF b with h | h
  · apply False.elim
    apply lh
    refine ⟨b,funext fun x => ?_⟩
    exact (congrArg (fun a => F a (g (ρ x))) (congrFun hb x)).trans (h _)
  have he : (fun x => F (f x) (g x)) ∘ ρ = g ∘ ρ := by
    funext x
    exact (congrArg (fun a => F a (g (ρ x))) (congrFun hb x)).trans (h _)
  rw [he]
  exact projection hg ((live_binary F lh).resolve_left lf)

variable {w : Op → ℕ} {b c : ℕ}

def Saves (ρ : BitString m → BitString n) (w : Op → ℕ) (b : ℕ) (S T : Pool n) (c : ℕ) : Prop :=
  ∃ r, Run (weightedRules w m) {project ρ S} {project ρ T} r ∧
    r+b*(paid ρ T).card ≤ c+b*(paid ρ S).card

theorem saves_gate (hv : Live ρ h → Run (weightedRules w m)
    {project ρ S} {insert (h ∘ ρ) (project ρ S)} c)
    (hp : (paid ρ (insert h S)).card ≤ (paid ρ S).card) :
    Saves ρ w b S (insert h S) c := by
  have he := Nat.mul_le_mul_left b hp
  unfold Saves
  by_cases hl : Live ρ h
  · rw [project_insert hl]
    exact ⟨_,hv hl,Nat.add_le_add_left he _⟩
  rw [project_dead hl]
  exact ⟨_,.refl _,by omega⟩

theorem saves_binary (F : Bool → Bool → Bool) (hF : ∀ a, (∀ d, F a d = a) ∨ (∀ d, F a d = d))
    (hc : ∀ x y, F x y = F y x) (hf : f ∈ S) (hg : g ∈ S) (hb : b ≤ c)
    (hv : Live ρ f → Live ρ g → Run (weightedRules w m)
      {project ρ S} {insert ((fun x => F (f x) (g x)) ∘ ρ) (project ρ S)} c) :
    Saves ρ w b S (insert (fun x => F (f x) (g x)) S) c := by
  by_cases hl : Live ρ f ∧ Live ρ g
  · exact saves_gate (fun _ => hv hl.1 hl.2)
      (both_live hf hg hl.1 hl.2 (fun i => uses_binary F))
  have he : project ρ (insert (fun x => F (f x) (g x)) S) = project ρ S := by
    by_cases lh : Live ρ (fun x => F (f x) (g x))
    · rw [project_insert lh]
      apply Set.insert_eq_of_mem
      by_cases lf : Live ρ f
      · have hh : (fun x => F (f x) (g x)) = (fun x => F (g x) (f x)) :=
          funext fun _ => hc _ _
        rw [hh] at lh ⊢
        exact collapse _ hF (fun lg => hl ⟨lf,lg⟩) hf lh
      exact collapse _ hF lf hg lh
    exact project_dead lh S
  have hu := Nat.mul_le_mul_left b (binary_step (ρ := ρ) hf hg
    (fun i => uses_binary F) (live_binary F))
  rw [Nat.mul_add,Nat.mul_one] at hu
  unfold Saves
  rw [he]
  exact ⟨_,.refl _,by omega⟩

theorem gate_savings (ρ : BitString m → BitString n) (hand : b ≤ w .and)
    (hor : b ≤ w .or) (S : Pool n) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    Saves ρ w b S (insert (applyGate o v) S) (w o) := by
  cases o with
  | const a =>
    exact saves_gate (fun hl => (hl ⟨a,rfl⟩).elim) (constant_step ρ S a)
  | not =>
    exact saves_gate (fun hl => weighted_gate_run w _ .not
      (fun _ => v 0 ∘ ρ) (fun _ => projection (hv 0) (live_neg hl)))
      (unary_step (hv 0) (fun i => uses_neg) live_neg)
  | and =>
    exact saves_binary Bool.and (by decide) Bool.and_comm (hv 0) (hv 1) hand
      (fun l r => weighted_gate_run w _ .and (fun i => v i ∘ ρ) (fun i =>
        projection (hv i) (by fin_cases i <;> assumption)))
  | or =>
    exact saves_binary Bool.or (by decide) Bool.or_comm (hv 0) (hv 1) hor
      (fun l r => weighted_gate_run w _ .or (fun i => v i ∘ ρ) (fun i =>
        projection (hv i) (by fin_cases i <;> assumption)))

end QGCT.Gap.Slices.Cut
