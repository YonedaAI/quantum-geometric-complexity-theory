module

public import QGCT.TensorPricing.GraphCost
public import QGCT.TensorPricing.SphereRate

/-!
# Three marked sites in an arbitrary finite graph

An edge has a positive integral dimension. Each vertex tensor is a
function of the external coordinates and edge labels at that vertex,
expressed here by an explicit locality law. The graph may have loops,
parallel edges and vertices unrelated to the marked sites.

Partitioning the vertices into three cells separates the edge labels
into three shared channels and three sets of internal coordinates.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
namespace QGCT.TensorPricing

structure Web (V E K : Type*) (r : ℕ) where
  mark : Fin 3 → V
  src : E → V
  dst : E → V
  dim : E → ℕ
  positive : ∀ e, 0 < dim e
  node : V → (Fin 3 → Fin r) → ((e : E) → Fin (dim e)) → K
  locality : ∀ v i j σ τ,
    (∀ t, mark t = v → i t = j t) →
    (∀ e, src e = v ∨ dst e = v → σ e = τ e) →
    node v i σ = node v j τ

namespace Web

variable {V E K : Type*} {r : ℕ} (W : Web V E K r)

abbrev State := (e : E) → Fin (W.dim e)

def contract [CommSemiring K] [Fintype V] [Fintype E] [DecidableEq E]
    (i j k : Fin r) : K :=
  ∑ σ : W.State, ∏ v, W.node v ![i,j,k] σ

def Diagonal [CommSemiring K] [Fintype V] [Fintype E] [DecidableEq E] : Prop :=
  ∀ i j k : Fin r, W.contract i j k = if i = j ∧ i = k then 1 else 0

def Separates (c : V → Fin 3) : Prop := ∀ i, c (W.mark i) = i

inductive Channel
  | ab | ac | bc | aa | bb | cc
  deriving DecidableEq

open Channel

def tag (i j : Fin 3) : Channel :=
  ![![aa,ab,ac], ![ab,bb,bc], ![ac,bc,cc]] i j

theorem tag_symm : ∀ i j : Fin 3, tag i j = tag j i := by decide

variable (c : V → Fin 3)

def channel (e : E) := tag (c (W.src e)) (c (W.dst e))

theorem incident (v : V) (e : E) (h : W.src e = v ∨ W.dst e = v) :
    ∃ j, W.channel c e = tag (c v) j := by
  rcases h with h|h
  · exact ⟨_, by rw [← h]; rfl⟩
  · refine ⟨c (W.src e),?_⟩
    rw [← h, tag_symm]
    rfl

abbrev Packet (t : Channel) := (e : {e : E // W.channel c e = t}) → Fin (W.dim e.val)

def blank (t : Channel) : W.Packet c t := fun e => ⟨0, W.positive e.val⟩

def unbundle : W.State ≃ ((t : Channel) → W.Packet c t) where
  toFun σ _ e := σ e.val
  invFun x e := x (W.channel c e) ⟨e,rfl⟩
  left_inv _ := rfl
  right_inv x := by
    funext t e
    obtain ⟨e,rfl⟩ := e
    rfl

abbrev Tuple := W.Packet c ab × W.Packet c ac × W.Packet c bc ×
  W.Packet c aa × W.Packet c bb × W.Packet c cc

def unpack (x : W.Tuple c) : (t : Channel) → W.Packet c t
  | ab => x.1
  | ac => x.2.1
  | bc => x.2.2.1
  | aa => x.2.2.2.1
  | bb => x.2.2.2.2.1
  | cc => x.2.2.2.2.2

def pack : ((t : Channel) → W.Packet c t) ≃ W.Tuple c where
  toFun x := (x ab, x ac, x bc, x aa, x bb, x cc)
  invFun := W.unpack c
  left_inv x := by funext t; cases t <;> rfl
  right_inv _ := rfl

def split : W.State ≃ W.Tuple c := (W.unbundle c).trans (W.pack c)

theorem local_congr (hc : W.Separates c) {v : V} {i : Fin 3} (hv : c v = i)
    {x y : Fin 3 → Fin r} (hi : x i = y i) {b b' : W.Tuple c}
    (he : ∀ j, W.unpack c b (tag i j) = W.unpack c b' (tag i j)) :
    W.node v x ((W.split c).symm b) = W.node v y ((W.split c).symm b') := by
  apply W.locality
  · intro t ht
    have : t = i := (hc t).symm.trans (by rw [ht,hv])
    rwa [this]
  · intro e he'
    obtain ⟨j,hj⟩ := W.incident c v e he'
    rw [hv] at hj
    have h : W.unpack c b (W.channel c e) = W.unpack c b' (W.channel c e) := by
      rw [hj]; exact he j
    exact congrFun h ⟨e,rfl⟩

variable [Fintype V] [Field K]

/-- A product of vertex coefficients, before summing out the internal bonds. -/
def cell (i : Fin 3) (x : Fin r) (b : W.Tuple c) : K :=
  ∏ v : {v : V // c v = i}, W.node v.val (fun _ => x) ((W.split c).symm b)

def sideA (x : Fin r) (p : W.Packet c ab) (s : W.Packet c ac) (u : W.Packet c aa) : K :=
  W.cell c 0 x (p,s,W.blank c _,u,W.blank c _,W.blank c _)

def sideB (x : Fin r) (p : W.Packet c ab) (q : W.Packet c bc) (u : W.Packet c bb) : K :=
  W.cell c 1 x (p,W.blank c _,q,W.blank c _,u,W.blank c _)

def sideC (x : Fin r) (s : W.Packet c ac) (q : W.Packet c bc) (u : W.Packet c cc) : K :=
  W.cell c 2 x (W.blank c _,s,q,W.blank c _,W.blank c _,u)

theorem product_by_cell (hc : W.Separates c) (i j k : Fin r)
    (p : W.Packet c ab) (s : W.Packet c ac) (q : W.Packet c bc)
    (x : W.Packet c aa) (y : W.Packet c bb) (z : W.Packet c cc) :
    (∏ v, W.node v ![i,j,k] ((W.split c).symm (p,s,q,x,y,z))) =
      W.sideA c i p s x * (W.sideB c j p q y * W.sideC c k s q z) := by
  rw [← Fintype.prod_fiberwise c, Fin.prod_univ_three, mul_assoc]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_)
  · refine prod_congr rfl fun v _ => W.local_congr c hc v.property ?_ ?_
    · rfl
    intro t; fin_cases t <;> rfl
  · refine prod_congr rfl fun v _ => W.local_congr c hc v.property ?_ ?_
    · rfl
    intro t; fin_cases t <;> rfl
  · refine prod_congr rfl fun v _ => W.local_congr c hc v.property ?_ ?_
    · rfl
    intro t; fin_cases t <;> rfl

end Web
end QGCT.TensorPricing
