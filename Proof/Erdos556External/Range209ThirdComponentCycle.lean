module
import all Erdos556External.ThirdComponentLinks
import all Erdos556External.JoinAtPathEndpoint
import all Erdos556External.BicycleCyclePair
import all Erdos556External.PanconnectedByDeletion

/-! Christian Hissibini, private. Close the two compressed links with
prescribed interior paths. The half-open cycle check uses the original
four terminal labels and the actual disjointness of the links. -/
namespace Erdos556External.Range209ThirdComponentCycle

open SimpleGraph Erdos556.OddWindows ActualOddBase ThirdComponentLinks
set_option autoImplicit false
open scoped Classical
universe u

def ExactPaths {V : Type u} (G : SimpleGraph V) (pool : Finset V) : Prop :=
  ∀ x∈pool,∀ y∈pool,x≠y → ∀ l : Nat,2≤l → l<pool.card →
    ∃ P : Path G.Adj (l+1),P.vertex ⟨0,by omega⟩=x ∧
      P.vertex ⟨l,by omega⟩=y ∧ ∀ i,P.vertex i∈pool

theorem closes {V : Type u} [Fintype V] {m : Nat} (large : 104≤m)
    (G : SimpleGraph V) (A B X : Finset V) (L : Links G A B X)
    (few : X.card≤30) (apart : ∀ x∈A,x∉B)
    (sizeA : 3≤A.card) (sizeB : 3≤B.card)
    (totalRoom : 2*m-3≤(A.card-1)+(B.card-1))
    (pathsA : ExactPaths G A) (pathsB : ExactPaths G B) :
    (labelled G).HasCycleLength (2*m+1) := by
  classical
  let x₀ := L.left 0
  let x₁ := L.left 1
  let y₀ := L.right 0
  let y₁ := L.right 1
  let a := L.length 0
  let b := L.length 1
  have linksBudget : a+b≤X.card+8 := L.totalLength
  have aPositive : 2≤a := L.minLength 0
  have bPositive : 2≤b := L.minLength 1
  let rest := 2*m+1-(a+b)
  let p := min (A.card-1) (rest-2)
  let q := rest-p
  have remaining : 4≤rest ∧ rest≤2*m-3 := by dsimp only [rest];omega
  have chosen : 2≤p ∧ p<A.card ∧ 2≤q ∧ q<B.card := by dsimp only [p,q];omega
  have length : (a+q)+(b+p)=2*m+1 := by dsimp only [q,rest] at *;omega
  have leftDistinct : x₁≠x₀ := fun same=>
    (by decide : (1 : Fin 2)≠0) (L.distinctLeft same)
  have rightDistinct : y₀≠y₁ := fun same=>
    (by decide : (0 : Fin 2)≠1) (L.distinctRight same)
  obtain ⟨P,startP,endP,inA⟩ := pathsA x₁ (L.terminals 1).1 x₀ (L.terminals 0).1
    leftDistinct p chosen.1 chosen.2.1
  obtain ⟨Q,startQ,endQ,inB⟩ := pathsB y₀ (L.terminals 0).2.1 y₁ (L.terminals 1).2.1
    rightDistinct q chosen.2.2.1 chosen.2.2.2
  obtain ⟨U,startU,endU,originalU⟩ := JoinAtPathEndpoint.reverse (fun _ _ e=>e.symm) (L.paths 1)
  have fromY : U.vertex ⟨0,by omega⟩=y₁ := startU.trans (L.terminals 1).2.2.2
  have toX : U.vertex ⟨b,by omega⟩=x₁ := endU.trans (L.terminals 1).2.2.1
  have noNewA (i : Fin (b+1)) (h : U.vertex i∈A) : U.vertex i=x₁ := by
    obtain ⟨j,same⟩ := originalU i
    rw [same] at h ⊢
    exact L.cleanLeft 1 j h
  have noNewB (i : Fin (b+1)) (h : U.vertex i∈B) : U.vertex i=y₁ := by
    obtain ⟨j,same⟩ := originalU i
    rw [same] at h ⊢
    exact L.cleanRight 1 j h
  have forwardMeeting (i : Fin (a+1)) (j : Fin (q+1))
      (collision : (L.paths 0).vertex i=Q.vertex j) : i.val=a ∧ j.val=0 := by
    have enters : (L.paths 0).vertex i∈B := by rw [collision];exact inB j
    have terminals := L.terminals 0
    have atEnd := L.cleanRight 0 i enters
    exact ⟨congrArg Fin.val ((L.paths 0).injective (atEnd.trans terminals.2.2.2.symm)),
      congrArg Fin.val (Q.injective (collision.symm.trans (atEnd.trans startQ.symm)))⟩
  have backwardMeeting (i : Fin (b+1)) (j : Fin (p+1))
      (collision : U.vertex i=P.vertex j) : i.val=b ∧ j.val=0 := by
    have enters : U.vertex i∈A := by rw [collision];exact inA j
    have atEnd := noNewA i enters
    exact ⟨congrArg Fin.val (U.injective (atEnd.trans toX.symm)),
      congrArg Fin.val (P.injective (collision.symm.trans (atEnd.trans startP.symm)))⟩
  obtain ⟨first,startF,endF,seenF⟩ := JoinAtPathEndpoint.join (L.paths 0) Q (by omega)
    ((L.terminals 0).2.2.2.trans startQ.symm) forwardMeeting
  obtain ⟨last,startL,endL,seenL⟩ := JoinAtPathEndpoint.join U P (by omega)
    (toX.trans startP.symm) backwardMeeting
  have firstFrom : first.vertex ⟨0,by omega⟩=x₀ := startF.trans (L.terminals 0).2.2.1
  have firstTo : first.vertex ⟨a+q,by omega⟩=y₁ := endF.trans endQ
  have lastFrom : last.vertex ⟨0,by omega⟩=y₁ := startL.trans fromY
  have lastTo : last.vertex ⟨b+p,by omega⟩=x₀ := endL.trans endP
  let e := Fintype.equivFin V
  let APath := (BicycleCyclePair.labelledPath G first).reframe (congrArg e firstFrom) (congrArg e firstTo)
  let BPath := (BicycleCyclePair.labelledPath G last).reframe (congrArg e lastFrom) (congrArg e lastTo)
  have distinctPaths : ∀ i j,i.val<a+q → j.val<b+p → APath.vertex i≠BPath.vertex j := by
    intro i j beforeI beforeJ labelledEqual
    have same : first.vertex i=last.vertex j := e.injective labelledEqual
    rcases seenF i with ⟨k,_,fromLink⟩ | ⟨k,fromShore⟩ <;>
      rcases seenL j with ⟨l,_,toLink⟩ | ⟨l,toShore⟩
    · obtain ⟨r,old⟩ := originalU l
      exact L.separated 0 1 (by decide) k r
        (fromLink.symm.trans (same.trans (toLink.trans old)))
    · have firstInside : (L.paths 0).vertex k∈A := by
        rw [←fromLink,same,toShore]
        exact inA l
      have endLabel : last.vertex j=x₀ := same.symm.trans (fromLink.trans (L.cleanLeft 0 k firstInside))
      have atEnd := congrArg Fin.val (last.injective (endLabel.trans lastTo.symm))
      change j.val=b+p at atEnd
      omega
    · have backInside : U.vertex l∈B := by rw [←toLink,←same,fromShore];exact inB k
      have endLabel : first.vertex i=y₁ := same.trans (toLink.trans (noNewB l backInside))
      have atEnd := congrArg Fin.val (first.injective (endLabel.trans firstTo.symm))
      change i.val=a+q at atEnd
      omega
    have equal : Q.vertex k=P.vertex l := fromShore.symm.trans (same.trans toShore)
    exact apart (P.vertex l) (inA l) (by rw [←equal];exact inB k)
  have result := (labelled G).cycle_of_two_paths APath BPath (by omega) (by omega) distinctPaths
  rw [length] at result
  exact result

private theorem dense_paths {V : Type u} [Fintype V] (G : SimpleGraph V)
    (side : Finset V) (size : 5≤side.card) {d : Nat} (room : side.card+2≤2*d)
    (minimum : ∀ v∈side,d≤(side.filter (G.Adj v)).card) : ExactPaths G side := by
  classical
  let W := {v : V // v∈side}
  let H := G.induce {v | v∈side}
  have order : Fintype.card W=side.card := Fintype.card_coe side
  have rows (v : W) : (side.filter (G.Adj v.val)).card=TwoPathExtension.degree H.Adj v := by
    let filtered := side.filter (G.Adj v.val)
    let labels : {w : V // w∈filtered} ≃ {w : W // H.Adj v w} :=
      { toFun := fun w=>⟨⟨w.val,(Finset.mem_filter.mp w.property).1⟩,
          (Finset.mem_filter.mp w.property).2⟩
        invFun := fun w=>⟨w.val.val,Finset.mem_filter.mpr ⟨w.val.property,w.property⟩⟩
        left_inv := fun w=>Subtype.ext rfl
        right_inv := fun w=>Subtype.ext (Subtype.ext rfl) }
    have same := Fintype.card_congr labels
    rw [Fintype.card_coe] at same
    exact same
  have strong (v : W) : Fintype.card W+2≤2*TwoPathExtension.degree H.Adj v := by
    rw [order,←rows]
    exact room.trans (Nat.mul_le_mul_left 2 (minimum v.val v.property))
  intro x hx y hy distinct l lower upper
  let a : W := ⟨x,hx⟩
  let b : W := ⟨y,hy⟩
  obtain ⟨P⟩ := PanconnectedByDeletion.prescribed_path H (by change 5≤Fintype.card W;rw [order];exact size) strong
    (x := a) (y := b) (fun same=>distinct (congrArg Subtype.val same)) lower
    (by change l<Fintype.card W;rw [order];exact upper)
  exact ⟨⟨fun i=>(P.path.vertex i).val,
      fun _ _ same=>P.path.injective (Subtype.ext same),fun i=>P.path.step i⟩,
    congrArg Subtype.val P.starts,congrArg Subtype.val P.ends,fun i=>(P.path.vertex i).property⟩

theorem from_dense_parts {V : Type u} [Fintype V] {m : Nat} (large : 104≤m)
    (G : SimpleGraph V) (A B C X : Finset V) (d : Nat)
    (few : X.card≤30) (minimumD : m-1≤d)
    (aSize : d+1≤A.card) (bSize : d+1≤B.card)
    (aDense : A.card+2≤2*d) (bDense : B.card+2≤2*d) (cDense : C.card+5≤2*d)
    (degA : ∀ v∈A,d≤(A.filter (G.Adj v)).card)
    (degB : ∀ v∈B,d≤(B.filter (G.Adj v)).card)
    (degC : ∀ v∈C,d≤(C.filter (G.Adj v)).card)
    (clean : ∀ x∈A,x∉B ∧ x∉C) (other : ∀ y∈B,y∉C)
    (cover : ∀ x,x∈A ∨ x∈B ∨ x∈C ∨ x∈X)
    (noEdge : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    (connected : ∀ S : Set V,S.ncard<2 → (G.induce Sᶜ).Connected) :
    (labelled G).HasCycleLength (2*m+1) := by
  obtain ⟨L⟩ := recruit G A B C X clean other cover noEdge (by omega) (by omega) connected d degC cDense
  exact closes large G A B X L few (fun x hx=>(clean x hx).1) (by omega) (by omega) (by omega)
    (dense_paths G A (by omega) aDense degA) (dense_paths G B (by omega) bDense degB)

#print axioms closes
#print axioms from_dense_parts

end Erdos556External.Range209ThirdComponentCycle
