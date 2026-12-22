module
public meta import Lean.PrivateName
import all C13HamiltonianBipartiteRemainder
import all C13HamiltonianPredecessors

/-! Christian Hissibini, private. Removing the retained exterior
pair preserves the exact density threshold. A bipartite remainder
has the two prescribed paths needed to close the odd target. -/
namespace Erdos556External.C13HamiltonianPairRemainder

open RamseyC12 C12RostaFrame C12ShortCircumference
open C13HamiltonianBipartiteRemainder
open C13BipartiteDefects (side member)
open C13HamiltonianPredecessors (Two)
set_option autoImplicit false

macro "pairFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13HamiltonianOutsidePair name.getId))

private theorem points {n : Nat} (G : Graph n) (room : 2≤n) (P : Two G) :
    (List.finRange n).Perm ([P.first,P.second]++(List.finRange (n-2)).map P.retained.vertices) :=
  (pairFact% Erdos556External.C13HamiltonianOutsidePair.range_plus_two) G P.retained
    (by omega) P.first P.second P.different P.freshFirst P.freshSecond

private theorem occupies {n : Nat} {G : Graph n} (room : 2≤n) (P : Two G) {t : Fin n}
    (first : t≠P.first) (second : t≠P.second) : ∃ i,P.retained.vertices i=t := by
  have member := (points G room P).mem_iff.mp (List.mem_finRange t)
  exact List.mem_map.mp ((List.mem_append.mp member).resolve_left (by simp [first,second]))
    |>.imp (fun i h=>h.2)

private theorem outside_degree {n : Nat} (G : Graph n) (room : 2≤n) (P : Two G)
    (x : Fin n) (which : x=P.first ∨ x=P.second) :
    (relation G).degreeIn (List.finRange n) x=
      1+(relation G).degreeIn ((List.finRange (n-2)).map P.retained.vertices) x := by
  classical
  let H := relation G
  have permutation := (points G room P).countP_eq (fun t=>decide (H.Adj x t))
  change H.degreeIn (List.finRange n) x=
    H.degreeIn ([P.first,P.second]++(List.finRange (n-2)).map P.retained.vertices) x at permutation
  have small : H.degreeIn [P.first,P.second] x=1 := by
    rcases which with eq|eq
    · rw [eq]
      have e : H.Adj P.first P.second := P.edge
      simp [RamseyC9.Graph.degreeIn,H.loopless,e]
    rw [eq]
    have e : H.Adj P.second P.first := H.symmetric P.edge
    simp [RamseyC9.Graph.degreeIn,H.loopless,e]
  rw [permutation,H.degreeIn_append,small]

theorem density {n : Nat} (G : Graph n) (room : 15≤n) (P : Two G)
    (avoidPrevious : ¬G.ContainsCycle (n-1)) (odd : ¬(relation G).Bipartite)
    (dense : (n-1)*(n-1)+4<4*G.edgeCount) :
    (n-2-1)*(n-2-1)+4<4*(G.induced P.retained.vertices P.retained.vertices.injective).edgeCount := by
  classical
  let H := relation G
  let T := (List.finRange (n-2)).map P.retained.vertices
  let J := G.induced P.retained.vertices P.retained.vertices.injective
  have sumCap := C13HamiltonianOutsidePair.cap G P.retained (m:=n-2) (by omega) (by omega)
    P.first P.second P.different P.freshFirst P.freshSecond P.edge
    (by rwa [show n-2+1=n-1 by omega]) odd
  have paid := H.edgeCountIn_perm (points G (by omega) P)
  rw [H.edgeCountIn_finRange,H.edgeCountIn_append,edge_count G] at paid
  have front : H.edgeCountIn [P.first,P.second]=1 := by
    have edge : H.Adj P.first P.second := P.edge
    simp [RamseyC9.Graph.edgeCountIn,RamseyC9.Graph.degreeIn,edge]
  have inner := H.edgeCountIn_induced P.retained.vertices (List.finRange (n-2))
  rw [RamseyC9.Graph.edgeCountIn_finRange] at inner
  have eqGraph : H.induced P.retained.vertices=relation J := by
    cases G
    rfl
  rw [eqGraph,edge_count J] at inner
  change G.edgeCount=H.edgeCountIn [P.first,P.second]+H.edgeCountIn T+
    (H.degreeIn T P.first+H.degreeIn T P.second+0) at paid
  rw [front,←inner] at paid
  have first := outside_degree G (by omega) P P.first (Or.inl rfl)
  have second := outside_degree G (by omega) P P.second (Or.inr rfl)
  change H.degreeIn (List.finRange n) P.first=1+H.degreeIn T P.first at first
  change H.degreeIn (List.finRange n) P.second=1+H.degreeIn T P.second at second
  change H.degreeIn (List.finRange n) P.first+H.degreeIn (List.finRange n) P.second≤n-1 at sumCap
  have identity : (n-1)*(n-1)=(n-2-1)*(n-2-1)+4*(n-2) := by
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤n by omega)
    have first : 3+q-1=q+2 := by omega
    have second : 3+q-2=q+1 := by omega
    rw [first,second,show q+1-1=q by omega]
    ring
  rw [identity] at dense
  change (n-2-1)*(n-2-1)+4<4*J.edgeCount
  omega

private theorem extend {n : Nat} (G : Graph n) (room : 2≤n) (P : Two G)
    (K : Cut (G.induced P.retained.vertices P.retained.vertices.injective)) (c : Bool)
    (avoidA : ∀ i,K.part i=c → ¬(relation G).Adj P.first (P.retained.vertices i))
    (avoidB : ∀ i,K.part i= !c → ¬(relation G).Adj P.second (P.retained.vertices i)) :
    (relation G).Bipartite := by
  classical
  let H := relation G
  let E := P.retained.vertices
  let colour (v : Fin n) := if ha : v=P.first then c else if hb : v=P.second then !c
    else K.part (Classical.choose (occupies room P ha hb))
  have first : colour P.first=c := by simp [colour]
  have second : colour P.second= !c := by simp [colour,P.different.symm]
  have within (i : Fin (n-2)) : colour (E i)=K.part i := by
    have a : E i≠P.first := fun eq=>P.freshFirst ⟨i,eq⟩
    have b : E i≠P.second := fun eq=>P.freshSecond ⟨i,eq⟩
    dsimp only [colour]
    rw [dite_eq_right a,dite_eq_right b]
    exact congrArg K.part (E.injective (Classical.choose_spec (occupies room P a b)))
  have atFirst (v : Fin n) (edge : H.Adj P.first v) : colour v≠c := by
    have av : v≠P.first := fun eq=>H.loopless P.first (eq ▸ edge)
    by_cases bv : v=P.second
    · rw [bv,second]
      cases c <;> decide
    obtain ⟨i,rfl⟩ := occupies room P av bv
    rw [within]
    exact fun eq=>avoidA i eq edge
  have atSecond (v : Fin n) (edge : H.Adj P.second v) : colour v≠!c := by
    have bv : v≠P.second := fun eq=>H.loopless P.second (eq ▸ edge)
    by_cases av : v=P.first
    · rw [av,first]
      cases c <;> decide
    obtain ⟨i,rfl⟩ := occupies room P av bv
    rw [within]
    exact fun eq=>avoidB i eq edge
  refine ⟨colour,?_⟩
  intro u v edge equal
  by_cases au : u=P.first
  · subst u
    exact atFirst v edge (equal.symm.trans first)
  by_cases bu : u=P.second
  · subst u
    exact atSecond v edge (equal.symm.trans second)
  by_cases av : v=P.first
  · subst v
    exact atFirst u (H.symmetric edge) (equal.trans first)
  by_cases bv : v=P.second
  · subst v
    exact atSecond u (H.symmetric edge) (equal.trans second)
  obtain ⟨i,rfl⟩ := occupies room P au bu
  obtain ⟨j,rfl⟩ := occupies room P av bv
  rw [within,within] at equal
  exact K.proper i j edge equal

theorem bipartite_cycle {n : Nat} (G : Graph n) (room : 16≤n) (P : Two G)
    (odd : ¬(relation G).Bipartite)
    (K : Cut (G.induced P.retained.vertices P.retained.vertices.injective)) : G.ContainsCycle 13 := by
  classical
  let H := relation G
  let E := P.retained.vertices
  let a := P.first
  let b := P.second
  let sees (u : Fin n) (c : Bool) : Prop := ∃ i∈side K.part c,H.Adj u (E i)
  have closeAcross (u : Fin n) (out : u∉Set.range E) (left : sees u false) (right : sees u true) :
      G.ContainsCycle 13 := by
    obtain ⟨i,hi,p⟩ := left
    obtain ⟨j,hj,q⟩ := right
    exact close_opposite G E K false u out i j hi hj p q
  by_cases firstBoth : sees a false ∧ sees a true
  · exact closeAcross a P.freshFirst firstBoth.1 firstBoth.2
  by_cases secondBoth : sees b false ∧ sees b true
  · exact closeAcross b P.freshSecond secondBoth.1 secondBoth.2
  have compatible (c : Bool) : ¬(¬sees a c ∧ ¬sees b (!c)) := fun nomem=>
    odd (extend G (by omega) P K c
      (fun i hi edge=>nomem.1 ⟨i,(member K.part c i).mpr hi,edge⟩)
      (fun i hi edge=>nomem.2 ⟨i,(member K.part (!c) i).mpr hi,edge⟩))
  have c0 := compatible false
  have c1 := compatible true
  simp only [Bool.not_false,Bool.not_true] at c0 c1
  obtain ⟨c,inA,inB⟩ : ∃ c,sees a c ∧ sees b c := by
    by_contra none
    have none0 : ¬(sees a false ∧ sees b false) := fun h=>none ⟨false,h⟩
    have none1 : ¬(sees a true ∧ sees b true) := fun h=>none ⟨true,h⟩
    tauto
  have samePart {u : Fin n} (only : ¬(sees u false ∧ sees u true)) (hit : sees u c)
      (i : Fin (n-2)) (edge : H.Adj u (E i)) : i∈side K.part c := by
    by_contra bad
    have other : K.part i= !c := by
      have different : K.part i≠c := fun eq=>bad ((member K.part c i).mpr eq)
      cases c <;> cases atI : K.part i <;> simp_all
    have live : sees u (!c) := ⟨i,(member K.part (!c) i).mpr other,edge⟩
    cases c
    · exact only ⟨hit,live⟩
    exact only ⟨live,hit⟩
  obtain ⟨x,hx,ax⟩ := inA
  obtain ⟨y,hy,by_⟩ := inB
  have hitA : sees a c := ⟨x,hx,ax⟩
  by_cases different : x≠y
  · exact close_same G E K c a b P.freshFirst P.freshSecond P.edge x y hx hy different ax by_
  have eq : x=y := Classical.byContradiction different
  subst y
  have hitB : sees b c := ⟨x,hy,by_⟩
  by_cases alternative : ∃ i∈side K.part c, i≠x ∧ H.Adj a (E i)
  · obtain ⟨i,hi,ne,attached⟩ := alternative
    exact close_same G E K c a b P.freshFirst P.freshSecond P.edge i x hi hx ne attached by_
  by_cases alternativeB : ∃ i∈side K.part c, i≠x ∧ H.Adj b (E i)
  · obtain ⟨i,hi,ne,attached⟩ := alternativeB
    exact close_same G E K c a b P.freshFirst P.freshSecond P.edge x i hx hi ne.symm ax attached
  have cheap (u : Fin n) (only : ¬(sees u false ∧ sees u true)) (hit : sees u c)
      (unique : ¬∃ i∈side K.part c,i≠x ∧ H.Adj u (E i))
      (which : u=P.first ∨ u=P.second) : H.degreeIn (List.finRange n) u≤2 := by
    have total := outside_degree G (by omega) P u which
    change H.degreeIn (List.finRange n) u=1+H.degreeIn ((List.finRange (n-2)).map E) u at total
    have single : ∀ i,H.Adj u (E i) → i=x := by
      intro i edge
      exact Classical.byContradiction (fun ne=>unique ⟨i,samePart only hit i edge,ne,edge⟩)
    have bound : (H.degreeIn ((List.finRange (n-2)).map E) u)≤1 := by
      have count := (pairFact% Erdos556External.C13HamiltonianOutsidePair.degree) G P.retained u
      change H.degreeIn ((List.finRange (n-2)).map E) u=_ at count
      rw [count]
      have sub : (pairFact% Erdos556External.C13HamiltonianOutsidePair.touches) G P.retained u⊆{x} := by
        intro i hi
        have edge := (pairFact% Erdos556External.C13HamiltonianOutsidePair.contact).mp hi
        exact Finset.mem_singleton.mpr (single i edge)
      exact (Finset.card_le_card sub).trans (by simp)
    omega
  have lowA := cheap a firstBoth hitA alternative (Or.inl rfl)
  have lowB := cheap b secondBoth hitB alternativeB (Or.inr rfl)
  have lower := P.lower
  change n-3≤H.degreeIn (List.finRange n) a+H.degreeIn (List.finRange n) b at lower
  omega

#print axioms density
#print axioms bipartite_cycle
end Erdos556External.C13HamiltonianPairRemainder
