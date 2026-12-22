module
public meta import Lean.PrivateName
import all C36ShortBridgeRoute
import all C36ShortExceptionalBridge
import all C28TwoMoreFourRows

namespace Erdos556External.C28TwoMoreConnectivity
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open Even47DetourIncidence
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

macro "c32ExtendedShortFromList%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `Erdos556External.PathExtension `Erdos556External.PathExtension.from_list))

theorem linked {V : Type u} [Fintype V] {p δ margin links : Nat} (G : SimpleGraph V)
    (minimum : ∀ w,δ≤degree G.Adj w) (stock : p+1<δ)
    (density : Fintype.card V+margin≤4*δ) (room : (p+2)/2+(p+3-margin)≤δ+2)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (pLong : 3≤p) (cut : p+1≤links)
    (noGrowth : ¬C36PathGrowth.ExtendsShort P) (x y : Outside P) (distinct : x.val≠y.val)
    (first : G.Adj (P.vertex 0) x.val) (last : G.Adj y.val (P.vertex ⟨3,by omega⟩))
    (noCrossX : ¬G.Adj x.val (P.vertex ⟨2,by omega⟩)) (noCrossY : ¬G.Adj y.val (P.vertex ⟨1,by omega⟩)) :
    G.Adj x.val y.val := by
  by_contra noEdge
  have absent : ¬Extends P := fun extension=>noGrowth (C36PathGrowth.of_extends extension)
  let L := C36ShortFourRows.Left G P pLong x
  let R := C36ShortFourRows.Right G P pLong y
  let anchor := beacon P 0 (by omega) x.val y.val
  have separated (z : Outside P) (left : L z) (right : R z) : False := by
    obtain ⟨i,lo,li⟩ : ∃ i : Fin 4,i.val≤1 ∧ G.Adj (anchor i) z.val :=
      left.elim (fun e=>⟨0,by decide,e⟩) (fun e=>⟨1,by decide,e⟩)
    obtain ⟨j,hi,rj⟩ : ∃ j : Fin 4,2≤j.val ∧ G.Adj (anchor j) z.val :=
      right.elim (fun e=>⟨2,by decide,e⟩) (fun e=>⟨3,by decide,e⟩)
    exact absent (from_common_neighbor (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P 0 (by omega) x.val y.val distinct x.property y.property first last i j (by omega)
      z.val z.property li rj)
  have xMiss : ¬L x ∧ ¬R x := by
    constructor
    · intro hit
      rcases hit with xx|px
      · exact G.irrefl xx
      exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
        P x.val x.property 0 ⟨1,by omega⟩ rfl first.symm px.symm)
    intro hit
    exact hit.elim (fun e=>noCrossX e.symm) (fun e=>noEdge e.symm)
  have yMiss : ¬L y ∧ ¬R y := by
    constructor
    · intro hit
      exact hit.elim noEdge (fun e=>noCrossY e.symm)
    intro hit
    rcases hit with py|yy
    · exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
        P y.val y.property ⟨2,by omega⟩ ⟨3,by omega⟩ rfl py.symm last)
    exact G.irrefl yy
  have awayX (a : Outside P) (hit : L a ∨ R a) : x.val≠a.val := by
    intro equal
    have same : x=a := Subtype.ext equal
    subst a
    exact hit.elim xMiss.1 xMiss.2
  have awayY (a : Outside P) (hit : L a ∨ R a) : y.val≠a.val := by
    intro equal
    have same : y=a := Subtype.ext equal
    subst a
    exact hit.elim yMiss.1 yMiss.2
  have leftMiss {a z : Outside P} (la : L a) (mz : ¬L z ∧ ¬R z) : a.val≠z.val := by
    intro equal
    exact mz.1 ((Subtype.ext equal : a=z) ▸ la)
  have rightMiss {z b : Outside P} (mz : ¬L z ∧ ¬R z) (rb : R b) : z.val≠b.val := by
    intro equal
    exact mz.2 ((Subtype.ext equal : z=b).symm ▸ rb)
  have leftRight {a b : Outside P} (la : L a) (rb : R b) : a.val≠b.val := by
    intro equal
    exact separated a la ((Subtype.ext equal : a=b).symm ▸ rb)
  have xAvoidRight {w b : Outside P} (rb : R b) (wb : G.Adj w.val b.val) : x.val≠w.val := by
    intro equal
    exact separated b (Or.inl (equal.symm ▸ wb)) rb
  have yAvoidLeft {a z : Outside P} (la : L a) (az : G.Adj a.val z.val) : y.val≠z.val := by
    intro equal
    exact separated a la (Or.inr (equal.symm ▸ az.symm))
  rcases C28TwoMoreFourRows.find G minimum stock density room connected P pLong cut absent x y distinct
    first last noCrossX noCrossY noEdge with ⟨a,z,b,la,mz,rb,az,zb⟩|⟨a,z,w,b,la,mz,mw,rb,az,zw,wb⟩
  · apply noGrowth
    refine C36ShortBridgeRoute.one G P pLong x y a z b distinct first last la rb ?_ ?_
      (leftMiss la mz) (leftRight la rb) (rightMiss mz rb) az zb
    · intro q mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with h|h|h <;> rw [h]
      · exact awayX a (Or.inl la)
      · exact xAvoidRight rb zb
      exact awayX b (Or.inr rb)
    intro q mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h <;> rw [h]
    · exact awayY a (Or.inl la)
    · exact yAvoidLeft la az
    exact awayY b (Or.inr rb)
  have xw := xAvoidRight rb wb
  have yz := yAvoidLeft la az
  have xa := awayX a (Or.inl la)
  have xb := awayX b (Or.inr rb)
  have ya := awayY a (Or.inl la)
  have yb := awayY b (Or.inr rb)
  apply noGrowth
  by_cases ex : x.val=z.val
  · have same : x=z := Subtype.ext ex
    subst z
    exact C36ShortExceptionalBridge.from_x G P pLong x y w b distinct first last rb xb
      (fun eq=>noEdge (eq ▸ zw)) yb.symm zw wb
  by_cases ey : y.val=w.val
  · have same : y=w := Subtype.ext ey
    subst w
    exact C36ShortExceptionalBridge.to_y G P pLong x y a z distinct first last la xa ex ya.symm az zw
  refine C36ShortBridgeRoute.two G P pLong x y a z w b distinct first last la rb ?_ ?_
    (leftMiss la mz) (leftRight la rb) (rightMiss mz rb) (leftMiss la mw) (G.ne_of_adj zw) (rightMiss mw rb) az zw wb
  · intro q mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h <;> rw [h]
    · exact xa
    · exact ex
    · exact xw
    exact xb
  intro q mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h <;> rw [h]
  · exact ya
  · exact yz
  · exact ey
  exact yb


#print axioms linked
end Erdos556External.C28TwoMoreConnectivity
