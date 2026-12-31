module

public import QGCT.Cycles.SatCloudCertificate

/-!
# Nondeterministic degree on an isolated vertex

Alternation over the switch cube works in any abelian group, including
characteristic two. A low-order sum cannot have a unique exceptional
value at a tagged vertex.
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


variable {m : ℕ} {A : Type*} [AddCommGroup A]

def Low (n k : ℕ) (g : Word → A) :=
  ∃ t : ℕ, ∃ h : Fin t → Word → A, (∀ i, Local n k (h i)) ∧
    ∀ x : Word, x.length = n → g x = ∑ i, h i x

def orient (b : Bool) : A →+ A :=
  if b then AddMonoidHom.id A else -AddMonoidHom.id A

theorem orient_neg (b : Bool) (a : A) : orient (!b) a = -orient b a := by
  cases b <;> simp [orient]

theorem orient_zero (b : Bool) (a : A) : orient b a = 0 ↔ a = 0 := by
  cases b <;> simp [orient]

theorem alternating (g : BitString d → A) (j : Fin d)
    (h : ∀ u, g (flip j u) = g u) :
    ∑ u, orient (bitParity u) (g u) = 0 := by
  refine sum_involution (fun u _ => flip j u) (fun u _ => ?_)
    (fun u _ _ => flip_ne j u) (fun _ _ => mem_univ _) (fun u _ => flip_twice j u)
  rw [h,parity_flip,orient_neg,add_neg_cancel]

theorem Low.alternating {g : Word → A} (h : Low n k g)
    {F : BitString (k+1) → Word} (hF : Layout F) (hl : ∀ u, (F u).length = n) :
    ∑ u, orient (bitParity u) (g (F u)) = 0 := by
  obtain ⟨t,a,ha,he⟩ := h
  simp only [fun u => he _ (hl u),map_sum]
  rw [sum_comm]
  refine sum_eq_zero (fun i _ => ?_)
  obtain ⟨j,hj⟩ := (ha i).missed hF hl
  exact CloudGeometry.alternating (fun u => a i (F u)) j hj

theorem Low.rigid {g : Word → A} (h : Low n k g)
    {F : BitString (k+1) → Word} (hF : Layout F) (hl : ∀ u, (F u).length = n)
    (c : A) (he : ∀ u, u ≠ on (k+1) → g (F u) = c) :
    g (F (on (k+1))) = c := by
  have hz : ∑ u, orient (bitParity u) (g (F u) - c) = 0 := by
    simp only [map_sub,sum_sub_distrib,h.alternating hF hl]
    rw [CloudGeometry.alternating (fun _ : BitString (k+1) => c) 0 (fun _ => rfl),sub_zero]
  rw [sum_eq_single_of_mem (on _) (mem_univ _) (fun v _ hv => by
    rw [he v hv,sub_self,map_zero])] at hz
  exact sub_eq_zero.mp ((orient_zero ..).mp hz)

theorem Low.forced {g : Word → A} (h : Low n k g)
    (c : A) (hd : ∀ y : Word, y.length = n → y ∉ sat.language → g y = c)
    {x : Word} (hx : x.length = n) {F : BitString (k+1) → Word} (hF : Isolated F x) :
    g x = c := by
  have hl (u) := (hF.2.1 u).trans hx
  simpa only [hF.2.2.1] using h.rigid hF.1 hl c
    (fun u hu => hd _ (hl _) (hF.2.2.2 _ hu))

theorem Low.tag {g : Word → A} (h : Low (QGCT.Relay.width m) k g)
    (c : A) (hd : ∀ y : Word, y.length = QGCT.Relay.width m → y ∉ sat.language → g y = c)
    (hk : k < m * (4*m+9)) {x : Word} (hx : x.length = m) (j : ℕ) :
    g (QGCT.Relay.tag x j) = c := by
  obtain ⟨F,hF⟩ := tag_isolated x j (k := k) (by rwa [hx])
  exact h.forced c hd (by rw [tag_length,hx]) hF

theorem Low.no_peak {φ : Bool → A} (hφ : Function.Injective φ)
    (h : Low n k (φ ∘ f)) {x : Word} (hx : x.length = n) :
    ¬ Peak f x (k+1) := by
  rintro ⟨F,hF,he⟩
  have hl (u) := (hF.2.1 u).trans hx
  have hz := h.rigid hF.1 hl (φ (!f x))
    (fun u hu => congrArg φ (Bool.eq_not_of_ne (mt (he u).mp hu)))
  rw [hF.2.2.1] at hz
  exact (Bool.not_eq_self (f x)).mp (hφ hz).symm

theorem Low.mixed {φ : Bool → A} (hφ : Function.Injective φ)
    (h : Low (QGCT.Relay.width m) k (φ ∘ f)) (hm : 2 ≤ m)
    (hk : k < m * (4*m+9)) (q : ℕ) : Mixed f m q := by
  by_contra hno
  obtain ⟨x,hx,hp⟩ := QGCT.Relay.positive hm
  obtain ⟨S,hs,he⟩ := no_mixed_peaks hm hno hk hx hp
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_le q |>.trans_lt hs)
  exact Low.no_peak hφ h (by rw [tag_length,hx]) (he j hj).2


end CloudGeometry

end QGCT.Cycles
