module

public import QGCT.Gap.SliceMinor
public import QGCT.Voting.Substitution

/-!
# A singleton with only two possible triple-disjunction slices

The selector may compute any Boolean function g. In each slice the
chosen wire is a raw projection. In the unsliced computation, fixing
four payload bits recovers g itself at a cost of two constants.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {r b δ : ℕ} {p : Pool (r+4) → ℕ}

def payload (r : ℕ) (i : Fin 4) : BooleanFunction (r+4) := fun x => x (Fin.natAdd r i)

def selected (g : BooleanFunction r) : BooleanFunction (r+4) := fun x =>
  if g (fun j => x (Fin.castAdd 4 j)) then payload r 2 x else payload r 3 x

def tagged (g : BooleanFunction r) : BooleanFunction (r+4) :=
  joinBit (payload r 0) (joinBit (payload r 1) (selected g))

@[simp] theorem payload_tag (s : BitString r) (i : Fin 4) (x : BitString 4) :
    payload r i (tags r 4 s x) = x i := Fin.append_right _ _ _

@[simp] theorem selected_tag (g : BooleanFunction r) (s : BitString r) (x : BitString 4) :
    selected g (tags r 4 s x) = if g s then x 2 else x 3 := by
  have he : (fun j => tags r 4 s x (Fin.castAdd 4 j)) = s := funext (Fin.append_left s x)
  unfold selected
  rw [he,payload_tag,payload_tag]

theorem selected_seen (g : BooleanFunction r) :
    Seen (tags r 4) (inputs (r+4)) (selected g) := by
  intro s
  apply (tags_independent r 4).projections
  refine ⟨if g s then 2 else 3,?_⟩
  funext x
  simp only [Function.comp_apply,selected_tag]
  split <;> rfl

def leftTriple : Cover.Triple 4 := ⟨{0,1,2},by decide⟩
def rightTriple : Cover.Triple 4 := ⟨{0,1,3},by decide⟩

theorem tagged_slice (g : BooleanFunction r) (s : BitString r) :
    tagged g ∘ tags r 4 s =
      Cover.target (if g s then leftTriple else rightTriple) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  cases he : g s <;>
    simp [tagged,joinBit,he,leftTriple,rightTriple,Cover.target,Cover.clause]

theorem LocalBound.selected (h : LocalBound (tags r 4) p δ) (hp : GateBudget p b)
    (g : BooleanFunction r) : p {Slices.selected g} ≤ δ := by
  have hu := h _ _ (selected_seen g)
  rw [hp.free,zero_add] at hu
  exact (hp.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))).trans hu

theorem LocalBound.tagged (h : LocalBound (tags r 4) p δ) (hp : GateBudget p b)
    (g : BooleanFunction r) : p {Slices.tagged g} ≤ 2*b + δ := by
  let a := fun (x : BitString (r+4)) => ![payload r 0 x,payload r 1 x,Slices.selected g x]
  let T := insert (Slices.selected g) (inputs (r+4))
  have ht : p T ≤ δ := by simpa [T,hp.free] using h _ _ (selected_seen g)
  have ha (i : Fin 3) : (fun x => a x i) ∈ T := by
    fin_cases i
    · exact Or.inr ⟨Fin.natAdd r 0,rfl⟩
    · exact Or.inr ⟨Fin.natAdd r 1,rfl⟩
    · exact Or.inl rfl
  have hu := hp.substitution a ha orThree
  change p {Slices.tagged g} ≤ p T + complexity interpretation (single orThree)*b at hu
  rw [add_comm (2*b)]
  exact hu.trans (Nat.add_le_add ht (Nat.mul_le_mul_right _ orThree_cost))

def recover (r : ℕ) (s : BitString r) : BitString (r+4) :=
  tags r 4 s ![false,false,true,false]

@[simp] theorem recover_selected (g : BooleanFunction r) : selected g ∘ recover r = g := by
  funext s
  rw [Function.comp_apply,recover,selected_tag]
  cases g s <;> rfl

@[simp] theorem recover_tagged (g : BooleanFunction r) : tagged g ∘ recover r = g := by
  funext s
  rw [Function.comp_apply,tagged,joinBit,joinBit,recover,payload_tag,payload_tag,selected_tag]
  cases g s <;> rfl

theorem coordinate_bound (q : SubmodPrice r b) : q.value (Voting.coordinates (recover r)) ≤ 2*b := by
  obtain ⟨T,hi,hc,ht⟩ := (submod_budget q).constants
  apply le_trans _ ht
  apply q.mono
  rintro _ ⟨i,rfl⟩
  cases i using Fin.addCases with
  | left i =>
    exact hi ⟨i,funext fun x => (Fin.append_left x ![false,false,true,false] i).symm⟩
  | right i =>
    have he : (fun x => recover r x (Fin.natAdd r i)) =
        fun _ => ![false,false,true,false] i := funext fun x => Fin.append_right x _ i
    change (fun x => recover r x (Fin.natAdd r i)) ∈ T
    rw [he]
    exact hc _

theorem recover_bound (q : SubmodPrice r b) (f : BooleanFunction (r+4)) :
    q.value {f ∘ recover r} ≤ 2*b + (Voting.pullback q (recover r)).value {f} :=
  (Voting.pullback_singleton q _ _).trans (Nat.add_le_add_right (coordinate_bound q) _)

theorem recover_maximum (g : BooleanFunction r) :
    maximumPrice {g} ≤ 2 + maximumPrice {tagged g} := by
  obtain ⟨b,hb,q,hq⟩ := maximumPrice_attained {g}
  have hu := recover_bound q (tagged g)
  rw [recover_tagged] at hu
  rw [← hq]
  apply le_trans _ (add_le_add_right (price_le_maximum (Voting.pullback q (recover r)) hb {tagged g}) 2)
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb),add_mul,
    div_mul_cancel₀ _ (Nat.cast_pos.mpr hb : (0 : ℝ) < _).ne']
  exact_mod_cast hu

end QGCT.Gap.Slices
