module
public meta import Lean.PrivateName
import all Erdos556External.ModerateOddSeed
import all OddSevenCycleLossTwo
import all Odd22ShortNativePaths

/-! Christian Hissibini, private. The short odd bicycle survives the
surplus eight. Three disjoint adjacent pairs of a shortest seven-cycle
force any other vertex to miss three distinct deleted vertices.
Two disjoint edges of a shortest five-cycle force two misses. -/
namespace Erdos556External.Odd22ShortBicycle8

open SimpleGraph Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open TwoPathExtension (Outside degree outsideContacts)
open scoped Classical
set_option autoImplicit false

macro "lowSurplusSeedFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.InitialShortBicycle name.getId))

macro "seed16NoTriangle%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.no_triangle))
macro "seed16DegreeExcluding%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddSevenCycleLossTwo
    `Erdos556External.OddSevenCycleLossTwo.degree_after_deletion_excluding))

theorem short_bicycle {V:Type} [Fintype V] {δ t:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (stock:10≤δ) (dense:Fintype.card V+8 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 8 → (G.induce Sᶜ).Connected)
    (T:OddBase G t):∃p:Nat,p ≤ 10 ∧ Nonempty (Bicycle T p) := by
  classical
  let D:=InitialShortBicycle.baseVertices T
  have count:D.ncard=2*t+1:=InitialShortBicycle.baseVertices_card T
  have seven:D.ncard ≤ 7:=by have h:=T.small;omega
  let loss := if t≤1 then D.ncard else if t=2 then D.ncard-2 else D.ncard-3
  have minimum' : ∀ z : ↥(Dᶜ), δ-loss≤degree (G.induce Dᶜ).Adj z := by
    intro z
    have old := minimum z.val
    by_cases short : t≤1
    · have lost := degree_after_deletion G D z
      simp only [loss,short,ite_true]
      omega
    by_cases five : t=2
    · subst t
      have missOne {i j : Fin 5} (edge : G.Adj (T.path.vertex i) (T.path.vertex j)) :
          ∃ k, (k=i ∨ k=j) ∧ ¬G.Adj z.val (T.path.vertex k) := by
        by_cases meets : G.Adj z.val (T.path.vertex i)
        · exact ⟨j,Or.inr rfl,fun other=>(seed16NoTriangle%) G T
            (by decide : 2≤2) z.val _ _ meets other edge⟩
        exact ⟨i,Or.inl rfl,meets⟩
      obtain ⟨i,inFirst,firstMiss⟩ := missOne (i:=0) (j:=1) (T.path.step 0)
      obtain ⟨j,inSecond,secondMiss⟩ := missOne (i:=2) (j:=3) (T.path.step 2)
      let a := T.path.vertex i
      let b := T.path.vertex j
      have different : a≠b := by
        intro same
        have eq := T.path.injective same
        rcases inFirst with rfl|rfl <;> rcases inSecond with rfl|rfl <;> contradiction
      have included : ({a,b} : Set V)⊆D := by
        intro v member
        rcases (show v=a ∨ v=b by simpa using member) with rfl|rfl
        · exact ⟨i,rfl⟩
        exact ⟨j,rfl⟩
      have absent : ∀ v∈({a,b} : Set V),¬G.Adj z.val v := by
        intro v member
        rcases (show v=a ∨ v=b by simpa using member) with rfl|rfl
        · exact firstMiss
        exact secondMiss
      have lost := (seed16DegreeExcluding%) G D ({a,b} : Set V) z included absent
      have size : ({a,b} : Set V).ncard=2 := by
        have eq : ((({a,b} : Finset V) : Set V)) = ({a,b} : Set V) := by simp
        rw [←eq, Set.ncard_coe_finset,Finset.card_pair different]
      rw [size] at lost
      simp only [loss,show ¬2≤1 by decide,ite_false,ite_true]
      omega
    have small := T.small
    have equal : t=3 := by omega
    subst t
    have missOne {i j : Fin 7} (edge : G.Adj (T.path.vertex i) (T.path.vertex j)) :
        ∃ k, (k=i ∨ k=j) ∧ ¬G.Adj z.val (T.path.vertex k) := by
      by_cases meets : G.Adj z.val (T.path.vertex i)
      · exact ⟨j,Or.inr rfl,fun other=>(seed16NoTriangle%) G T
          (by decide : 2≤3) z.val _ _ meets other edge⟩
      exact ⟨i,Or.inl rfl,meets⟩
    obtain ⟨i,inFirst,firstMiss⟩ := missOne (i:=1) (j:=2) (T.path.step 1)
    obtain ⟨j,inSecond,secondMiss⟩ := missOne (i:=4) (j:=5) (T.path.step 4)
    obtain ⟨k,inThird,thirdMiss⟩ := missOne (i:=6) (j:=0) T.close
    let a := T.path.vertex i
    let b := T.path.vertex j
    let c := T.path.vertex k
    have different : a≠b := by
      intro same
      have eq := T.path.injective same
      rcases inFirst with rfl|rfl <;> rcases inSecond with rfl|rfl <;> contradiction
    have ac : a≠c := by
      intro same
      have eq := T.path.injective same
      rcases inFirst with rfl|rfl <;> rcases inThird with rfl|rfl <;> contradiction
    have bc : b≠c := by
      intro same
      have eq := T.path.injective same
      rcases inSecond with rfl|rfl <;> rcases inThird with rfl|rfl <;> contradiction
    have subset : ({a,b,c} : Set V)⊆D := by
      intro v member
      rcases (show v=a ∨ v=b ∨ v=c by simpa using member) with rfl|rfl|rfl
      · exact ⟨i,rfl⟩
      · exact ⟨j,rfl⟩
      exact ⟨k,rfl⟩
    have absent : ∀ v∈({a,b,c} : Set V),¬G.Adj z.val v := by
      intro v member
      rcases (show v=a ∨ v=b ∨ v=c by simpa using member) with rfl|rfl|rfl
      · exact firstMiss
      · exact secondMiss
      exact thirdMiss
    have lost := (seed16DegreeExcluding%) G D ({a,b,c} : Set V) z subset absent
    have size : ({a,b,c} : Set V).ncard=3 := by
      have eq : ((({a,b,c} : Finset V) : Set V)) = ({a,b,c} : Set V) := by simp
      rw [←eq, Set.ncard_coe_finset]
      have out : a∉({b,c} : Finset V) := by simp [different,ac]
      rw [Finset.card_insert_of_notMem out,Finset.card_pair bc]
    rw [size] at lost
    simp only [loss,show ¬3≤1 by decide,show ¬3=2 by decide,ite_false]
    omega
  have order := complement_order D
  have dense' : Fintype.card ↥(Dᶜ) < 4*(δ-loss+1) := by
    dsimp only [loss]
    split_ifs <;> omega
  have connected':(G.induce Dᶜ).Connected:=connected D (by omega)
  let u:=T.path.vertex ⟨0,by omega⟩
  let v:=T.path.vertex ⟨t,by omega⟩
  have uv:u≠v := by
    intro same
    have indices:=congrArg Fin.val (T.path.injective same)
    change 0=t at indices
    have h:=T.positive
    omega
  have many (a:V):2 ≤ outsideContacts T.path a := by
    have split:=TwoPathExtension.degree_split T.path a
    have contact:=TwoPathExtension.contacts_bound T.path a
    have min:=minimum a
    have cap:=T.small
    omega
  let X:={x:Outside T.path // G.Adj u x.val}
  let Y:={y:Outside T.path // G.Adj v y.val}
  obtain ⟨x⟩:Nonempty X:=Fintype.card_pos_iff.mp (by exact lt_of_lt_of_le (by decide:0<2) (many u))
  obtain ⟨y,different⟩:=(lowSurplusSeedFact% Erdos556External.InitialShortBicycle.exists_value_ne)
    (fun y:Y=>y.val.val) (by intro a b same;exact Subtype.ext (Subtype.ext same)) (many v) x.val.val
  let xD:↥(Dᶜ):=⟨x.val.val,by rintro ⟨i,same⟩;exact x.val.property i same⟩
  let yD:↥(Dᶜ):=⟨y.val.val,by rintro ⟨i,same⟩;exact y.val.property i same⟩
  have differentD:xD≠yD:=by intro same;exact different (congrArg Subtype.val same).symm
  obtain ⟨q,bound,Q,firstQ,lastQ⟩:=Odd22ShortNativePaths.between (G.induce Dᶜ) minimum' dense' connected' xD yD
  have positive:1 ≤ q := by
    by_contra absent
    have index:(⟨0,by omega⟩:Fin (q+1))=⟨q,by omega⟩:=Fin.ext (by omega)
    exact differentD (firstQ.symm.trans ((congrArg Q.vertex index).trans lastQ))
  let pool:List V:=(Finset.univ:Finset ↥(Dᶜ)).toList.map Subtype.val
  have outside:∀z∈pool,z∉D := by
    intro z member
    obtain ⟨w,_,same⟩:=List.mem_map.mp member
    exact same ▸ w.property
  let route:LayerRoutes.Route G.Adj pool q x.val.val y.val.val :=
    { path:={
        vertex:=fun i=>(Q.vertex i).val
        injective:=by intro i j same;exact Q.injective (Subtype.ext same)
        step:=by intro i;exact Q.step i }
      starts:=congrArg Subtype.val firstQ
      ends:=congrArg Subtype.val lastQ
      inside:=by intro i;exact List.mem_map.mpr ⟨Q.vertex i,by simp,rfl⟩ }
  have uIn:u∈D:=⟨⟨0,by omega⟩,rfl⟩
  have vIn:v∈D:=⟨⟨t,by omega⟩,rfl⟩
  have uFresh:u∉pool:=fun member=>outside u member uIn
  have vFresh:v∉u::pool := by
    intro member
    rcases List.mem_cons.mp member with same|old
    · exact uv same.symm
    · exact outside v old vIn
  let framed:=(route.prepend u uFresh x.property).append v vFresh y.property.symm
  let B:Bicycle T (q+1+1):=
    { long:=by omega
      standard:=framed.path
      first:=framed.starts
      last:=framed.ends
      clean:=by
        intro i j same
        have member:=framed.inside i
        rw [same] at member
        rcases List.mem_cons.mp member with atV|rest
        · right
          have equal:=T.path.injective atV
          exact congrArg Fin.val equal
        · rcases List.mem_cons.mp rest with atU|old
          · left
            have equal:=T.path.injective atU
            exact congrArg Fin.val equal
          · exact False.elim (outside _ old ⟨j,rfl⟩) }
  exact ⟨q+1+1,by omega,⟨B⟩⟩

#print axioms short_bicycle

end Erdos556External.Odd22ShortBicycle8
