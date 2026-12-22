module
import all Erdos556External.ActualOddBase
import all Erdos556External.ShortNativePaths

/-! Private necessary support, Christian Hissibini. The actual81-connected
core admits a short standard path after deleting a supplied odd base<=7.
This uses the stronger connectivity of the actual core, not all BFG5.1.
The bound is standard length3..10 (bicycle length<=14), explicitly adapted
for the intended large-m consumer. It is not the original bound3/4. -/
namespace Erdos556External.InitialShortBicycle
open SimpleGraph Erdos556.OddWindows
open Erdos556External.GraphBicycles Erdos556External.ActualCoreComponents
open TwoPathExtension (Outside degree outsideContacts)
open scoped Classical
universe u
set_option autoImplicit false

private theorem exists_value_ne {X:Type u} {V:Type u} [Fintype X]
    (f:X → V) (injective:Function.Injective f) (many:2 ≤ Fintype.card X) (a:V):
    ∃x:X,f x≠a := by
  classical
  by_contra absent
  have all:∀x:X,f x=a:=by intro x;by_contra h;exact absent ⟨x,h⟩
  have collapsed:Function.Injective (fun _x:X=>(Unit.unit:Unit)) := by
    intro x y _
    exact injective ((all x).trans (all y).symm)
  have bound:=Fintype.card_le_of_injective (fun _x:X=>(Unit.unit:Unit)) collapsed
  simp only [Fintype.card_unit] at bound
  omega

def baseVertices {V:Type u} {G:SimpleGraph V} {t:Nat} (T:OddBase G t):Set V:=
  Set.range T.path.vertex

theorem baseVertices_card {V:Type u} [Fintype V] {G:SimpleGraph V} {t:Nat}
    (T:OddBase G t):(baseVertices T).ncard=2*t+1 := by
  classical
  have counted:=Set.ncard_range_of_injective T.path.injective
  simpa only [baseVertices,Nat.card_eq_fintype_card,Fintype.card_fin] using counted

theorem construct {V:Type u} [Fintype V] {δ t:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (dense:Fintype.card V+1000 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 81 → (G.induce Sᶜ).Connected)
    (T:OddBase G t):∃p:Nat,p ≤ 10 ∧ Nonempty (Bicycle T p) := by
  classical
  let D:=baseVertices T
  have count:D.ncard=2*t+1:=baseVertices_card T
  have seven:D.ncard ≤ 7:=by have h:=T.small;omega
  have minimum':∀z:↥(Dᶜ),δ-D.ncard ≤ degree (G.induce Dᶜ).Adj z := by
    intro z
    have old:=minimum z.val
    have lost:=degree_after_deletion G D z
    omega
  have order:=complement_order D
  have dense':Fintype.card ↥(Dᶜ) < 4*(δ-D.ncard):=by omega
  have connected':(G.induce Dᶜ).Connected:=connected D (by omega)
  let u:=T.path.vertex ⟨0,by omega⟩
  let v:=T.path.vertex ⟨t,by omega⟩
  have differentUV:u≠v := by
    intro same
    have indices:=congrArg Fin.val (T.path.injective same)
    change 0=t at indices
    have positive:=T.positive
    omega
  have manyU:2 ≤ outsideContacts T.path u := by
    have split:=TwoPathExtension.degree_split T.path u
    have contact:=TwoPathExtension.contacts_bound T.path u
    have min:=minimum u
    have cap:=T.small
    omega
  have manyV:2 ≤ outsideContacts T.path v := by
    have split:=TwoPathExtension.degree_split T.path v
    have contact:=TwoPathExtension.contacts_bound T.path v
    have min:=minimum v
    have cap:=T.small
    omega
  let X:={x:Outside T.path // G.Adj u x.val}
  let Y:={y:Outside T.path // G.Adj v y.val}
  have xmany:2 ≤ Fintype.card X:=manyU
  have ymany:2 ≤ Fintype.card Y:=manyV
  obtain ⟨x⟩:Nonempty X:=Fintype.card_pos_iff.mp (by omega)
  obtain ⟨y,different⟩:=exists_value_ne (fun y:Y=>y.val.val)
    (by intro a b same;exact Subtype.ext (Subtype.ext same)) ymany x.val.val
  let xD:↥(Dᶜ):=⟨x.val.val,by rintro ⟨i,same⟩;exact x.val.property i same⟩
  let yD:↥(Dᶜ):=⟨y.val.val,by rintro ⟨i,same⟩;exact y.val.property i same⟩
  have differentD:xD≠yD:=by intro same;exact different (congrArg Subtype.val same).symm
  obtain ⟨q,bound,Q,firstQ,lastQ⟩:=
    ShortNativePaths.between (G.induce Dᶜ) minimum' dense' connected' xD yD
  have positive:1 ≤ q := by
    by_contra notPositive
    have index:(⟨0,by omega⟩:Fin (q+1))=⟨q,by omega⟩:=Fin.ext (by omega)
    exact differentD (firstQ.symm.trans ((congrArg Q.vertex index).trans lastQ))
  let L:Path G.Adj (q+1):=
    { vertex:=fun i=>(Q.vertex i).val
      injective:=by intro i j same;exact Q.injective (Subtype.ext same)
      step:=by intro i;exact Q.step i }
  have firstL:L.vertex ⟨0,by omega⟩=x.val.val:=congrArg Subtype.val firstQ
  have lastL:L.vertex ⟨q,by omega⟩=y.val.val:=congrArg Subtype.val lastQ
  have freshL:∀i j,T.path.vertex i≠L.vertex j:=by
    intro i j same
    exact (Q.vertex j).property ⟨i,same⟩
  have ux:u≠x.val.val:=x.val.property ⟨0,by omega⟩
  have yv:y.val.val≠v:=Ne.symm (y.val.property ⟨t,by omega⟩)
  let A:Path G.Adj 2:=Erdos556.IndexedPaths.ofList [u,x.val.val]
    ⟨by simp [ux],.cons x.property (.single _)⟩ rfl
  let E:Path G.Adj 2:=Erdos556.IndexedPaths.ofList [y.val.val,v]
    ⟨by simp [yv],.cons y.property.symm (.single _)⟩ rfl
  have sharedA:A.vertex ⟨1,by omega⟩=L.vertex ⟨0,by omega⟩:=firstL.symm
  have meetA:∀i j,A.vertex i=L.vertex j → i.val=1 ∧ j.val=0 := by
    intro i j same
    fin_cases i
    · change u=L.vertex j at same
      exact False.elim (freshL ⟨0,by omega⟩ j same)
    · change x.val.val=L.vertex j at same
      have indices:=congrArg Fin.val (L.injective (same.symm.trans firstL.symm))
      change j.val=0 at indices
      exact ⟨rfl,indices⟩
  let J:=PathRouting.join A L sharedA meetA
  have lastJ:J.vertex ⟨1+q,by omega⟩=y.val.val:=
    (PathRouting.join_last A L sharedA meetA).trans lastL
  have freshJV:∀i,J.vertex i≠v := by
    intro i same
    rcases PathRouting.join_support A L sharedA meetA i with ⟨s,support⟩|⟨s,support⟩
    · have actual:=support.symm.trans same
      fin_cases s
      · change u=v at actual
        exact differentUV actual
      · change x.val.val=v at actual
        exact x.val.property ⟨t,by omega⟩ actual.symm
    · exact freshL ⟨t,by omega⟩ s (same.symm.trans support)
  have sharedE:J.vertex ⟨1+q,by omega⟩=E.vertex ⟨0,by omega⟩:=lastJ
  have meetE:∀i j,J.vertex i=E.vertex j → i.val=1+q ∧ j.val=0 := by
    intro i j same
    fin_cases j
    · change J.vertex i=y.val.val at same
      have indices:=congrArg Fin.val (J.injective (same.trans lastJ.symm))
      change i.val=1+q at indices
      exact ⟨indices,rfl⟩
    · change J.vertex i=v at same
      exact False.elim (freshJV i same)
  let R:=PathRouting.join J E sharedE meetE
  let p:=1+q+1
  have cleanA:∀i j,A.vertex i=T.path.vertex j → j.val=0 := by
    intro i j same
    fin_cases i
    · change u=T.path.vertex j at same
      have indices:=congrArg Fin.val (T.path.injective same)
      change 0=j.val at indices
      omega
    · change x.val.val=T.path.vertex j at same
      exact False.elim (x.val.property j same.symm)
  have cleanJ:∀i j,J.vertex i=T.path.vertex j → j.val=0 := by
    intro i j same
    rcases PathRouting.join_support A L sharedA meetA i with ⟨s,support⟩|⟨s,support⟩
    · exact cleanA s j (support.symm.trans same)
    · exact False.elim (freshL j s (same.symm.trans support))
  have cleanE:∀i j,E.vertex i=T.path.vertex j → j.val=t := by
    intro i j same
    fin_cases i
    · change y.val.val=T.path.vertex j at same
      exact False.elim (y.val.property j same.symm)
    · change v=T.path.vertex j at same
      have indices:=congrArg Fin.val (T.path.injective same)
      change t=j.val at indices
      omega
  let B:Bicycle T p:=
    { long:=by dsimp only [p];omega
      standard:=R
      first:=(PathRouting.join_first J E sharedE meetE).trans
        (PathRouting.join_first A L sharedA meetA)
      last:=PathRouting.join_last J E sharedE meetE
      clean:=by
        intro i j same
        rcases PathRouting.join_support J E sharedE meetE i with ⟨s,support⟩|⟨s,support⟩
        · exact Or.inl (cleanJ s j (support.symm.trans same))
        · exact Or.inr (cleanE s j (support.symm.trans same)) }
  exact ⟨p,by dsimp only [p];omega,⟨B⟩⟩

#check construct
#print axioms construct
end Erdos556External.InitialShortBicycle
