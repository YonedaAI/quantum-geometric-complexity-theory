module

public import QGCT.Quantum.IndexPatch
public import QGCT.Quantum.IndexSurgery

/-!
# Fresh routes at every exceptional vertex

A complete patch supplies two tails and two heads per exceptional vertex
x. The base tour contains disjoint segments rₓ → x → sₓ → bₓ → cₓ.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm QGCT.BooleanSemantics

namespace QGCT.Quantum.Access

variable {m : ℕ} {X : Finset (Fin m)} {L : Finset (Fin (m*m))}

structure Routes (X : Finset (Fin m)) (L : Finset (Fin (m*m))) where
  left : (Bool × ↥X) ↪ Fin m
  right : (Bool × ↥X) ↪ Fin m
  freshL : ∀ i, left i ∉ X
  freshR : ∀ j, right j ∉ X
  apart : ∀ i j, left i ≠ right j
  arc : ∀ i j, finProdFinEquiv (left i,right j) ∈ L

theorem routes_exist {a p : ℕ} (ha : 1 ≤ a) (hp : 1 ≤ p) (hx : 2*X.card ≤ a)
    (hl : L ⊆ arcInputs m) (hc : threshold m a p < L.card) : Nonempty (Routes X L) := by
  obtain ⟨U,V,hu,hv,hux,hvx,huv,h⟩ := patch ha hp (X := X) (by omega) hl hc
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Bool × ↥X) ≤ Fintype.card ↥U by simpa using hx.trans hu)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Bool × ↥X) ≤ Fintype.card ↥V by simpa using hx.trans hv)
  exact ⟨⟨⟨_,Subtype.val_injective.comp f.injective⟩,⟨_,Subtype.val_injective.comp g.injective⟩,
    fun i => disjoint_left.mp hux (f i).property,fun j => disjoint_left.mp hvx (g j).property,
    fun i j e => disjoint_left.mp huv (f i).property ((show (g j).val = (f i).val from e.symm) ▸ (g j).property),
    fun i j => h _ (f i).property _ (g j).property⟩⟩

namespace Routes

variable (R : Routes X L)

def r (x : ↥X) := R.left (false,x)
def s (x : ↥X) := R.right (false,x)
def b (x : ↥X) := R.left (true,x)
def c (x : ↥X) := R.right (true,x)

lemma r_inj : Function.Injective R.r := fun _ _ h => congrArg Prod.snd (R.left.injective h)
lemma s_inj : Function.Injective R.s := fun _ _ h => congrArg Prod.snd (R.right.injective h)
lemma b_inj : Function.Injective R.b := fun _ _ h => congrArg Prod.snd (R.left.injective h)
lemma c_inj : Function.Injective R.c := fun _ _ h => congrArg Prod.snd (R.right.injective h)

lemma rb (i j : ↥X) : R.r i ≠ R.b j :=
  fun h => Bool.false_ne_true (congrArg Prod.fst (R.left.injective h))

lemma sc (i j : ↥X) : R.s i ≠ R.c j :=
  fun h => Bool.false_ne_true (congrArg Prod.fst (R.right.injective h))

lemma xl (i : ↥X) (j) : i.val ≠ R.left j := fun h => R.freshL _ (h ▸ i.property)
lemma xr (i : ↥X) (j) : i.val ≠ R.right j := fun h => R.freshR _ (h ▸ i.property)

def Segments (σ : Perm (Fin m)) : Prop :=
  ∀ i : ↥X, σ (R.r i) = i.val ∧ σ i.val = R.s i ∧
    σ (R.s i) = R.b i ∧ σ (R.b i) = R.c i

private lemma miss {T : Type} [Fintype T] {x : Fin m} {f : T → Fin m}
    (h : ∀ i, x ≠ f i) : x ∉ univ.image f := by
  intro hx
  obtain ⟨i,_,he⟩ := mem_image.mp hx
  exact h i he.symm

theorem build : ∃ σ : Perm (Fin m), σ.IsCycleOn Set.univ ∧ R.Segments σ := by
  let X₀ := univ.image (Subtype.val : ↥X → Fin m)
  let Y := univ.image R.s
  let Z := univ.image R.b
  let W := univ.image R.c
  let S := (X₀ ∪ Y ∪ Z ∪ W)ᶜ
  have hr (i) : R.r i ∈ S := mem_compl.mpr (notMem_union.mpr
    ⟨notMem_union.mpr ⟨notMem_union.mpr
      ⟨miss (fun j => (R.xl j _).symm),miss (fun _ => R.apart _ _)⟩,
      miss (R.rb i)⟩,miss (fun _ => R.apart _ _)⟩)
  have hx (i : ↥X) : i.val ∉ S := fun h => mem_compl.mp h (mem_union_left _
    (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))))
  have hy (i) : R.s i ∉ S ∪ X₀ := notMem_union.mpr
    ⟨fun h => mem_compl.mp h (mem_union_left _ (mem_union_left _
      (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))),miss (fun j => (R.xr j _).symm)⟩
  have hz (i) : R.b i ∉ S ∪ X₀ ∪ Y := notMem_union.mpr
    ⟨notMem_union.mpr ⟨fun h => mem_compl.mp h (mem_union_left _
      (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))),miss (fun j => (R.xl j _).symm)⟩,
      miss (fun _ => R.apart _ _)⟩
  have hw (i) : R.c i ∉ S ∪ X₀ ∪ Y ∪ Z := notMem_union.mpr
    ⟨notMem_union.mpr ⟨notMem_union.mpr ⟨fun h => mem_compl.mp h
      (mem_union_right _ (mem_image_of_mem _ (mem_univ i))),miss (fun j => (R.xr j _).symm)⟩,
      miss (fun j => (R.sc j i).symm)⟩,miss (fun _ => (R.apart _ _).symm)⟩
  obtain ⟨σ,hσ⟩ := card_pos.mp (show 0 < (cyclesOn S).card by
    rw [card_cyclesOn]; exact Nat.factorial_pos _)
  have hx' (i : ↥X) : i.val ∈ S ∪ X₀ := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have hy' (i) : R.s i ∈ S ∪ X₀ ∪ Y := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have hz' (i) : R.b i ∈ S ∪ X₀ ∪ Y ∪ Z := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  obtain ⟨σ₁,h₁,e₁,_⟩ := subdivide R.r Subtype.val R.r_inj Subtype.val_injective hr hx hσ
  obtain ⟨σ₂,h₂,e₂,f₂⟩ := subdivide Subtype.val R.s Subtype.val_injective R.s_inj hx' hy h₁
  obtain ⟨σ₃,h₃,e₃,f₃⟩ := subdivide R.s R.b R.s_inj R.b_inj hy' hz h₂
  obtain ⟨σ₄,h₄,e₄,f₄⟩ := subdivide R.b R.c R.b_inj R.c_inj hz' hw h₃
  have he : S ∪ X₀ ∪ Y ∪ Z ∪ W = univ := by
    unfold S
    rw [union_assoc,union_assoc,union_assoc]
    rw [union_comm]; simpa only [union_assoc] using union_compl (X₀ ∪ Y ∪ Z ∪ W)
  change σ₄ ∈ cyclesOn (S ∪ X₀ ∪ Y ∪ Z ∪ W) at h₄
  rw [he] at h₄
  refine ⟨σ₄,mem_cyclesOn_univ.mp h₄,fun i => ⟨?_,?_,?_,e₄ i⟩⟩
  · have hi := mem_union_left X₀ (hr i)
    rw [f₄ _ (mem_union_left Z (mem_union_left Y hi)) (R.rb i),
      f₃ _ (mem_union_left Y hi) (fun _ => R.apart _ _),
      f₂ _ hi (fun j => (R.xl j _).symm),e₁]
  · rw [f₄ _ (mem_union_left Z (mem_union_left Y (hx' i))) (fun _ => R.xl _ _),
      f₃ _ (mem_union_left Y (hx' i)) (fun _ => R.xr _ _),e₂]
  · rw [f₄ _ (mem_union_left Z (hy' i)) (fun _ => (R.apart _ _).symm),e₃]

end Routes
end QGCT.Quantum.Access
