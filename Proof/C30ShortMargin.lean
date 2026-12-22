module
public meta import Lean.PrivateName
import all C32ExtendedShortConnectivity

namespace Erdos556External.C30ShortMargin

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "c30ShortWithLink%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32ExtendedShortConnectivity `Erdos556External.C32ExtendedShortConnectivity.extend_with_link))

private theorem linked {V : Type u} [Fintype V] {p δ margin : Nat} (G : SimpleGraph V)
    (minimum : ∀ w,δ≤degree G.Adj w)
    (density : Fintype.card V+margin≤4*δ) (room : p+2≤margin)
    (P : Path G.Adj (p+1)) (pLong : 3≤p) (absent : ¬Extends P) (x y : Outside P)
    (distinct : x.val≠y.val) (first : G.Adj (P.vertex ⟨0,by omega⟩) x.val) (last : G.Adj y.val (P.vertex ⟨3,by omega⟩))
    (noCrossX : ¬G.Adj x.val (P.vertex ⟨2,by omega⟩)) (noCrossY : ¬G.Adj y.val (P.vertex ⟨1,by omega⟩)) :
    G.Adj x.val y.val := by
  classical
  by_contra noEdge
  let anchor := beacon P 0 (by omega) x.val y.val
  let R (r : Fin 4) (z : Outside P) := G.Adj (anchor r) z.val
  let A := Σ r : Fin 4,{z : Outside P // R r z}
  let Miss := {z : Outside P // ∀ r,¬R r z}
  have missesX (r : Fin 4) : ¬R r x := by
    fin_cases r
    · exact G.irrefl
    · intro e
      exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
        P x.val x.property ⟨0,by omega⟩ ⟨1,by omega⟩ rfl first.symm e.symm)
    · exact fun e=>noCrossX e.symm
    exact fun e=>noEdge e.symm
  have missesY (r : Fin 4) : ¬R r y := by
    fin_cases r
    · exact noEdge
    · exact fun e=>noCrossY e.symm
    · intro e
      exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
        P y.val y.property ⟨2,by omega⟩ ⟨3,by omega⟩ rfl e.symm last)
    exact G.irrefl
  have rows_unique (r s : Fin 4) (z : Outside P) (hr : R r z) (hs : R s z) : r=s := by
    by_contra ne
    have differentIndices : r.val≠s.val := fun v=>ne (Fin.ext v)
    by_cases increasing : r.val<s.val
    · exact absent (from_common_neighbor (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
        P 0 (by omega) x.val y.val distinct x.property y.property first last r s increasing
        z.val z.property hr hs)
    exact absent (from_common_neighbor (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P 0 (by omega) x.val y.val distinct x.property y.property first last s r (by omega)
      z.val z.property hs hr)
  let send : A ⊕ Miss → Outside P := Sum.elim (fun a=>a.2.val) Subtype.val
  have once : Function.Injective send := by
    rintro (⟨r,a⟩|a) (⟨s,b⟩|b) same
    · have vertices : a.val=b.val := same
      have equal : r=s := rows_unique r s a.val a.property (vertices ▸ b.property)
      subst s
      exact congrArg Sum.inl (congrArg (Sigma.mk r) (Subtype.ext vertices))
    · exact (b.property r ((show a.val=b.val from same) ▸ a.property)).elim
    · exact (a.property s ((show b.val=a.val from same.symm) ▸ b.property)).elim
    exact congrArg Sum.inr (Subtype.ext same)
  have count := Fintype.card_le_of_injective send once
  have members (r : Fin 4) : Fintype.card {z : Outside P // R r z}=outsideContacts P (anchor r) := rfl
  have four : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simp only [Fintype.card_sum,A,Fintype.card_sigma,members] at count
  simp [four,anchor,beacon] at count
  have countX : contacts P x.val+contacts P (P.vertex ⟨1,by omega⟩)≤p+2 := by
    by_contra! more
    exact absent (insert_one (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P 0 (by omega) x.val x.property first (by change p+3≤contacts P x.val+contacts P (P.vertex ⟨1,by omega⟩);omega))
  have countY : contacts P y.val+contacts P (P.vertex ⟨2,by omega⟩)≤p+2 := by
    by_contra! more
    exact absent (insert_one_right (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P 2 (by omega) y.val y.property last.symm (by change p+3≤contacts P y.val+contacts P (P.vertex ⟨2,by omega⟩);omega))
  have dx := degree_split P x.val
  have d1 := degree_split P (P.vertex ⟨1,by omega⟩)
  have d2 := degree_split P (P.vertex ⟨2,by omega⟩)
  have dy := degree_split P y.val
  have mX := minimum x.val
  have m1 := minimum (P.vertex ⟨1,by omega⟩)
  have m2 := minimum (P.vertex ⟨2,by omega⟩)
  have mY := minimum y.val
  have physical := card_outside P
  let representatives : Bool→Miss := fun b=>if b then ⟨x,missesX⟩ else ⟨y,missesY⟩
  have distinctRows : Function.Injective representatives := by
    intro a b eq
    have values := congrArg (fun z : Miss=>z.val.val) eq
    cases a <;> cases b
    · rfl
    · exact (distinct values.symm).elim
    · exact (distinct values).elim
    · rfl
  have misses : 2≤Fintype.card Miss := by
    simpa using Fintype.card_le_of_injective representatives distinctRows
  omega

theorem extend {V : Type u} [Fintype V] {δ p margin fan : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (enough : p+fan+3<δ)
    (counted : Fintype.card V-(p+1)<(fan+1)*(δ-(p+2)/2))
    (dense : Fintype.card V+margin≤4*δ) (room : p+2≤margin)
    (P : Path G.Adj (p+1)) (pLong : 3≤p) : C36PathGrowth.ExtendsShort P :=
  (c30ShortWithLink%) G minimum enough counted P pLong (fun noGrowth x y different first last offX offY =>
    linked G minimum dense room P pLong
      (fun extension=>noGrowth (C36PathGrowth.of_extends extension)) x y different first last offX offY)

theorem boundary {V : Type u} [Fintype V] {order : Nat} (G : SimpleGraph V)
    (row : order=71 ∨ order=75) (size : Fintype.card V+1=order)
    (minimum : ∀ v,(order+17)/4 ≤ degree G.Adj v)
    (P : Path G.Adj 16) : C36PathGrowth.ExtendsShort P := by
  apply extend (p:=15) (fan:=3) (margin:=18) G minimum ?_ ?_ ?_ (by decide) P (by decide)
  · rcases row with rfl|rfl <;> decide
  · rcases row with rfl|rfl <;> omega
  rcases row with rfl|rfl <;> omega

#print axioms extend
#print axioms boundary
end Erdos556External.C30ShortMargin
