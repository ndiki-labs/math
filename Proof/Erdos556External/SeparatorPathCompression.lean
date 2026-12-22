module
import all Erdos556External.PathRetainedSplice
import all Erdos556External.RoutePathTransport
import all Erdos556.IndexedPaths
import Mathlib.Data.Finset.Max

/-! Christian Hissibini, private. A link keeps its first and last visit
to the third part and at most one further vertex there. The latter is
selected outside the other link's reserved vertices. -/
namespace Erdos556External.SeparatorPathCompression

open Erdos556 Erdos556.OddWindows
set_option autoImplicit false
open scoped Classical
universe u

structure Extremes {V : Type u} {edge : V→V→Prop} {q : Nat}
    (P : Path edge (q+1)) (domain : Finset V) where
  entry : Fin (q+1)
  exit : Fin (q+1)
  enters : P.vertex entry∈domain
  exits : P.vertex exit∈domain
  between : ∀ i,P.vertex i∈domain → entry.val≤ i.val ∧ i.val≤exit.val

structure Prepared {V : Type u} {edge : V→V→Prop} {q : Nat}
    (P : Path edge (q+1)) (domain : Finset V) where
  ends : Finset V
  old : ∀ v∈ends,∃ i,P.vertex i=v
  sparse : ends.card≤2
  shape : (∀ i,P.vertex i∉domain) ∨
    ∃ E : Extremes P domain,ends={P.vertex E.entry,P.vertex E.exit}

theorem prepare {V : Type u} {edge : V→V→Prop} {q : Nat}
    (P : Path edge (q+1)) (domain : Finset V) : Nonempty (Prepared P domain) := by
  classical
  let hits := Finset.univ.filter (fun i=>P.vertex i∈domain)
  by_cases there : hits.Nonempty
  · let i := hits.min' there
    let j := hits.max' there
    have entered : P.vertex i∈domain := (Finset.mem_filter.mp (hits.min'_mem there)).2
    have left : P.vertex j∈domain := (Finset.mem_filter.mp (hits.max'_mem there)).2
    let E : Extremes P domain := ⟨i,j,entered,left,by
      intro k on
      have hk : k∈hits := Finset.mem_filter.mpr ⟨Finset.mem_univ _,on⟩
      exact ⟨hits.min'_le _ hk,hits.le_max' _ hk⟩⟩
    let ends : Finset V := {P.vertex i,P.vertex j}
    have card := Finset.card_insert_le (P.vertex i) ({P.vertex j} : Finset V)
    refine ⟨⟨ends,?_,by simpa only [ends,Finset.card_singleton] using card,Or.inr ⟨E,rfl⟩⟩⟩
    intro v belongs
    rcases Finset.mem_insert.mp belongs with first | last
    · exact ⟨i,first.symm⟩
    exact ⟨j,(Finset.mem_singleton.mp last).symm⟩
  refine ⟨⟨∅,by simp,by simp,Or.inl ?_⟩⟩
  intro k inside
  exact there ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside⟩⟩

structure Compressed {V : Type u} {edge : V→V→Prop} {q : Nat}
    (P : Path edge (q+1)) (domain avoid : Finset V) where
  length : Nat
  path : Path edge (length+1)
  starts : path.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩
  ends : path.vertex ⟨length,by omega⟩=P.vertex ⟨q,by omega⟩
  stock : Finset V
  sparse : stock.card≤3
  disjoint : ∀ v∈stock,v∉avoid
  inside : ∀ i,path.vertex i∈domain → path.vertex i∈stock
  outside : ∀ i,path.vertex i∉domain → ∃ j,path.vertex i=P.vertex j

private theorem tour {V : Type u} {edge : V→V→Prop} {x w y : V}
    (xw : x≠w) (xy : x≠y) (wy : w≠y) (first : edge x w) (last : edge w y) :
    ∃ T : Path edge 3,T.vertex ⟨0,by decide⟩=x ∧
      T.vertex ⟨1,by decide⟩=w ∧ T.vertex ⟨2,by decide⟩=y := by
  let xs := [x,w,y]
  let valid : Erdos556Splices.Simple edge xs := ⟨by simp [xs,xw,xy,wy],.cons first (.cons last (.single _))⟩
  exact ⟨IndexedPaths.ofList xs valid (g := 3) rfl,rfl,rfl,rfl⟩

theorem compress {V : Type u} {edge : V→V→Prop} {q : Nat}
    {P : Path edge (q+1)} {domain : Finset V} (S : Prepared P domain)
    (avoid : Finset V) (few : avoid.card≤3) (safe : ∀ v∈S.ends,v∉avoid)
    (loopless : ∀ x,¬edge x x)
    (common : ∀ x∈domain,∀ y∈domain,x≠y → ∀ stock : Finset V,stock.card≤3 →
      ∃ w∈domain,w∉stock ∧ edge x w ∧ edge w y) :
    Nonempty (Compressed P domain avoid) := by
  classical
  have retain (bound : ∀ i,P.vertex i∈domain → P.vertex i∈S.ends) :
      Nonempty (Compressed P domain avoid) :=
    ⟨⟨q,P,rfl,rfl,S.ends,by have h:=S.sparse;omega,safe,bound,fun i _=>⟨i,rfl⟩⟩⟩
  rcases S.shape with none | ⟨E,exactEnds⟩
  · exact retain (fun i h=>False.elim (none i h))
  have extremal (i : Fin (q+1)) (member : P.vertex i∈domain)
      (outside : i.val≤E.entry.val ∨ E.exit.val≤ i.val) : P.vertex i∈S.ends := by
    have limits := E.between i member
    rw [exactEnds]
    rcases outside with before | after
    · have same : i=E.entry := Fin.ext (by omega)
      rw [same]
      exact Finset.mem_insert_self _ _
    have same : i=E.exit := Fin.ext (by omega)
    rw [same]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  by_cases short : E.exit.val≤E.entry.val+1
  · apply retain
    intro i member
    have limits := E.between i member
    exact extremal i member (by omega)
  have ordered : E.entry.val<E.exit.val := by omega
  have distinct : P.vertex E.entry≠P.vertex E.exit := by
    intro same
    have indices := congrArg Fin.val (P.injective same)
    omega
  obtain ⟨w,inDomain,fresh,enter,leave⟩ := common (P.vertex E.entry) E.enters
    (P.vertex E.exit) E.exits distinct avoid few
  have fromEntry : P.vertex E.entry≠w := fun same=>loopless _ (same ▸ enter)
  have toExit : w≠P.vertex E.exit := fun same=>loopless _ (same ▸ leave)
  obtain ⟨walk,start,center,finish⟩ := tour fromEntry distinct toExit enter leave
  have outsideOld (i : Fin (q+1)) (kept : i.val≤E.entry.val ∨ E.exit.val≤ i.val) :
      P.vertex i≠w := by
    intro collision
    have belongs : P.vertex i∈domain := by rw [collision];exact inDomain
    have hit := extremal i belongs kept
    rw [exactEnds] at hit
    rcases Finset.mem_insert.mp hit with first | last
    · exact fromEntry (first.symm.trans collision)
    exact toExit (collision.symm.trans (Finset.mem_singleton.mp last))
  obtain ⟨P',beginning,ending,retained⟩ :=
    PathRetainedSplice.replace_segment P walk (by decide) E.entry E.exit ordered start finish (by
      intro i low high k kept
      have isOne : i=⟨1,by decide⟩ := Fin.ext (by change i.val=1; exact Nat.le_antisymm (Nat.le_of_lt_succ high) (Nat.succ_le_of_lt low))
      rw [isOne,center]
      exact outsideOld k kept)
  let stock := insert w S.ends
  have card := Finset.card_insert_le w S.ends
  have enough : stock.card≤3 := by
    change stock.card≤S.ends.card+1 at card
    have bound := S.sparse
    omega
  have separated : ∀ v∈stock,v∉avoid := by
    intro v member
    rcases Finset.mem_insert.mp member with rfl | endpoint
    · exact fresh
    exact safe v endpoint
  have witness (t : Fin (q-E.exit.val+E.entry.val+2+1)) :
      (∃ k : Fin (q+1),(k.val≤E.entry.val ∨ E.exit.val≤k.val) ∧ P'.vertex t=P.vertex k) ∨
        P'.vertex t=w := by
    rcases retained t with old | ⟨i,lo,hi,same⟩
    · exact Or.inl old
    have one : i=⟨1,by decide⟩ := Fin.ext (by change i.val=1; exact Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.succ_le_of_lt lo))
    exact Or.inr (same.trans ((congrArg walk.vertex one).trans center))
  refine ⟨⟨_,P',beginning,ending,stock,enough,separated,?_,?_⟩⟩
  · intro t member
    rcases witness t with ⟨k,kept,same⟩ | atNew
    · rw [same] at member ⊢
      exact Finset.mem_insert_of_mem (extremal k member kept)
    rw [atNew]
    exact Finset.mem_insert_self _ _
  intro t notIn
  rcases witness t with ⟨k,_,same⟩ | atNew
  · exact ⟨k,same⟩
  rw [atNew] at notIn
  exact False.elim (notIn inDomain)

/-- Both replacement interiors avoid the surviving vertices of the other
path. Their joint stock accounts for all third-part vertices that stay. -/
structure PairResult {V : Type u} {edge : V→V→Prop} {p q : Nat}
    (P : Path edge (p+1)) (Q : Path edge (q+1)) (domain : Finset V) where
  a : Nat
  b : Nat
  first : Path edge (a+1)
  second : Path edge (b+1)
  firstStarts : first.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩
  firstEnds : first.vertex ⟨a,by omega⟩=P.vertex ⟨p,by omega⟩
  secondStarts : second.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩
  secondEnds : second.vertex ⟨b,by omega⟩=Q.vertex ⟨q,by omega⟩
  disjoint : ∀ i j,first.vertex i≠second.vertex j
  stock : Finset V
  few : stock.card≤6
  firstIn : ∀ i,first.vertex i∈domain → first.vertex i∈stock
  secondIn : ∀ i,second.vertex i∈domain → second.vertex i∈stock
  firstOutside : ∀ i,first.vertex i∉domain → ∃ j,first.vertex i=P.vertex j
  secondOutside : ∀ i,second.vertex i∉domain → ∃ j,second.vertex i=Q.vertex j

theorem two_paths {V : Type u} {edge : V→V→Prop} {p q : Nat}
    (P : Path edge (p+1)) (Q : Path edge (q+1)) (domain : Finset V)
    (disjoint : ∀ i j,P.vertex i≠Q.vertex j)
    (loopless : ∀ x,¬edge x x)
    (common : ∀ x∈domain,∀ y∈domain,x≠y → ∀ stock : Finset V,stock.card≤3 →
      ∃ w∈domain,w∉stock ∧ edge x w ∧ edge w y) :
    Nonempty (PairResult P Q domain) := by
  classical
  obtain ⟨U⟩ := prepare P domain
  obtain ⟨W⟩ := prepare Q domain
  have initial (x : V) (left : x∈U.ends) (right : x∈W.ends) : False := by
    obtain ⟨i,first⟩ := U.old x left
    obtain ⟨j,last⟩ := W.old x right
    exact disjoint i j (first.trans last.symm)
  obtain ⟨L⟩ := compress U W.ends (W.sparse.trans (by decide)) initial loopless common
  have reserved (x : V) (right : x∈W.ends) (left : x∈L.stock) : False :=
    L.disjoint x left right
  obtain ⟨R⟩ := compress W L.stock L.sparse reserved loopless common
  have apart (i : Fin (L.length+1)) (j : Fin (R.length+1)) (same : L.path.vertex i=R.path.vertex j) :
      False := by
    by_cases inside : L.path.vertex i∈domain
    · have other : R.path.vertex j∈domain := by rw [←same];exact inside
      exact R.disjoint _ (R.inside j other) (same ▸ L.inside i inside)
    have other : R.path.vertex j∉domain := by rw [←same];exact inside
    obtain ⟨k,originL⟩ := L.outside i inside
    obtain ⟨l,originR⟩ := R.outside j other
    exact disjoint k l (originL.symm.trans (same.trans originR))
  have sparse : (L.stock∪R.stock).card≤6 := by
    have total := Finset.card_union_le L.stock R.stock
    have left := L.sparse
    have right := R.sparse
    omega
  exact ⟨⟨L.length,R.length,L.path,R.path,L.starts,L.ends,R.starts,R.ends,apart,
    L.stock∪R.stock,sparse,fun i h=>Finset.mem_union_left _ (L.inside i h),
    fun i h=>Finset.mem_union_right _ (R.inside i h),L.outside,R.outside⟩⟩

theorem common_from_degree {V : Type u} (G : SimpleGraph V) (domain : Finset V) (d : Nat)
    (minimum : ∀ x∈domain,d≤(domain.filter (G.Adj x)).card)
    (slack : domain.card+5≤2*d)
    (x : V) (hx : x∈domain) (y : V) (hy : y∈domain)
    (avoid : Finset V) (few : avoid.card≤3) :
    ∃ w∈domain,w∉avoid ∧ G.Adj x w ∧ G.Adj w y := by
  classical
  let X := domain.filter (G.Adj x)
  let Y := domain.filter (G.Adj y)
  have bound : (X∪Y).card≤domain.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have count := Finset.card_union_add_card_inter X Y
  have xDegree : d≤X.card := minimum x hx
  have yDegree : d≤Y.card := minimum y hy
  have many : 5≤(X∩Y).card := by omega
  have notAll : ¬X∩Y⊆avoid := fun covered=>by
    have inferred := Finset.card_le_card covered
    omega
  have outside : ∃ w∈X∩Y,w∉avoid := by
    by_contra! unavailable
    exact notAll (fun w member=>unavailable w member)
  obtain ⟨w,inBoth,available⟩ := outside
  obtain ⟨wx,wy⟩ := Finset.mem_inter.mp inBoth
  obtain ⟨within,enter⟩ := Finset.mem_filter.mp wx
  exact ⟨w,within,available,enter,(Finset.mem_filter.mp wy).2.symm⟩

#print axioms prepare
#print axioms compress
#print axioms two_paths
#print axioms common_from_degree

end Erdos556External.SeparatorPathCompression
