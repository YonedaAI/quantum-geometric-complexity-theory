module

public import QGCT.Quantum.PivotalPath

/-!
# A private two-step path and a second raw controller

If a private reader of j runs into a gate controlled by i, an
alternative reader of j cannot have an unrelated raw blocker. In the
complementary case, fixing two raw arguments and one other blocker
would erase all changes of i.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Pivotal

open QGCT.BooleanSemantics QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Promised (omitted Tags)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))} {i j l u : Fin (m*m)}
  {g h r s d t : Fin C.size} {w : Wire (m*m) C.size}

variable (f : Frame A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))

include f hm hc in
theorem controller (a : Stem A j) (ed : Reads C j d) (eg : Feeds C d g)
    (ei : Reads C i g) (ij : i ≠ j) (er : Reads C j r) (dr : d ≠ r)
    (el : Reads C l r) (jl : j ≠ l) : i = l := by
  by_contra il
  let z (u) := if u=i then bit C g else bit C r
  obtain ⟨x,y,hx,hy,hf⟩ := hamiltonian_resilient (m:=m) (k:=2) (by omega)
    j a.mem {i,l} (by simp [Ne.symm ij,jl]) (by simp [il]) z
  obtain ⟨s,t,es,et,cs,ct⟩ := path f hc ⟨d,ed⟩ (fun _ => a.open1) hy hf
  rcases f.seed_double a ed er dr es with rfl|rfl
  · obtain rfl := f.seed_sole a ed eg t et
    have hi : x i = bit C t := (hx i (by simp)).trans (by simp [z])
    exact unchanged (a.open2 ed eg).binary ei hi ((hy i ij).symm.trans hi) ct
  have hl : x l = bit C s := (hx l (by simp)).trans (by simp [z,Ne.symm il])
  exact unchanged (a.open1 er).binary el hl ((hy l jl.symm).symm.trans hl) cs

lemma force_pair {x : BitString (m*m)} {b : Bool} (hd : Binary C d)
    (ej : Reads C j d) (el : Reads C l d) (jl : j ≠ l) (hj : x j = b) (hl : x l = b) :
    traceAt C x (.gate d) = b := by
  rw [(hd.both ej el (fun h => jl (Wire.input.inj h))).eval]
  change logic _ (x j) (x l) = _
  rw [hj,hl,logic_same]

include f hm hc in
theorem double (a : Lone A i g) (bj : Stem A j) (bl : Stem A l)
    (ej : Reads C j d) (el : Reads C l d) (jl : j ≠ l)
    (ij : i ≠ j) (il : i ≠ l) (eg : Feeds C d g) : False := by
  have eo (u) (hu : Reads C i u) : OpenGate A u := a.safe.gate hu
  have hv := (info a.1).1
  have hd := (bj.open1 ej).binary
  have block {x y : BitString (m*m)} (xj : x j = bit C g) (xl : x l = bit C g)
      (hy : ∀ t, t ≠ i → x t = y t) : ¬Changes C x y g :=
    unchanged (eo g a.entry.2).binary eg (force_pair hd ej el jl xj xl)
      (force_pair hd ej el jl ((hy j ij.symm).symm.trans xj) ((hy l il.symm).symm.trans xl))
  obtain ⟨r,er,ne⟩ : ∃ r, Reads C i r ∧ r ≠ g := by
    obtain ⟨x,y,hx,hy,hf⟩ := hamiltonian_resilient (m:=m) (k:=2) (by omega)
      i hv {j,l} (by simp [ij,il]) (by simp [jl]) (fun _ => bit C g)
    obtain ⟨r,_,er,_,cr,_⟩ := path f hc ⟨g,a.entry.2⟩ eo hy hf
    exact ⟨r,er,fun e => block (hx j (by simp)) (hx l (by simp)) hy (e ▸ cr)⟩
  have ar := a.arm er ne f
  obtain ⟨u,eu,iu⟩ : ∃ u, Reads C u r ∧ i ≠ u := by
    by_contra! hn
    apply a.2.1
    refine mem_refund.mpr ⟨a.1,r,ar,?_,Or.inr hn⟩
    intro hh
    obtain ⟨v,hv',ev⟩ := mem_first.mp hh
    exact (info a.1).2.1 ((hn _ ev).symm ▸ hv')
  have hu := hamiltonian_resilient (m:=m) (k:=2) (by omega)
  have uj : u ≠ j := by
    rintro rfl
    exact il (one_neighbor hc hu f bj ⟨ij.symm,r,eu,er⟩ ⟨jl,d,ej,el⟩)
  have ul : u ≠ l := by
    rintro rfl
    exact ij (one_neighbor hc hu f bl ⟨il.symm,r,eu,er⟩ ⟨jl.symm,d,el,ej⟩)
  let z (v) := if v=u then bit C r else bit C g
  have cnt : ({j,l,u} : Finset _).card ≤ 3 := (card_insert_le _ _).trans
    (Nat.add_le_add_right card_le_two _)
  obtain ⟨x,y,hx,hy,hf⟩ := hamiltonian_resilient (m:=m) (k:=3) (by omega)
    i hv {j,l,u} (by simp [ij,il,iu]) cnt z
  obtain ⟨s,_,es,_,cs,_⟩ := path f hc ⟨g,a.entry.2⟩ eo hy hf
  rcases ar.pair a.entry.2 ne es with e|e
  · have he : x u = bit C r := (hx u (by simp)).trans (by simp [z])
    exact unchanged (eo _ er).binary eu he ((hy u iu.symm).symm.trans he) (e ▸ cs)
  exact block ((hx j (by simp)).trans (by simp [z,Ne.symm uj]))
    ((hx l (by simp)).trans (by simp [z,Ne.symm ul])) hy (e ▸ cs)

end QGCT.Quantum.Pivotal
