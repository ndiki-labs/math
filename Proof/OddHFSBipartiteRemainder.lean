module
public meta import Lean.PrivateName
import all OddHFSCutPaths
import all C13HamiltonianPairRemainder
import all OddHFSColourDelete

/-! Private extension of Christian Hissibini's C13 proofs for general odd targets.
A Hamiltonian bipartite remainder attaches to one or two actual omitted vertices. -/
namespace Erdos556External.OddHFSBipartiteRemainder

open RamseyC12 C12RostaFrame C12ShortCircumference
open C13BipartiteDefects (side size_sum member)
open C13PathsOnDisjointSets (On connect closes)
open C13HamiltonianBipartiteRemainder (Cut)
open C13HamiltonianPredecessors (Two)
set_option autoImplicit false

macro "oddHFSPairRemainder%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13HamiltonianPairRemainder name.getId))

macro "oddHFSOriginalPair%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13HamiltonianOutsidePair name.getId))

private theorem supply {m k : Nat} {G : Graph m} (K : Cut G) (c : Bool)
    (size : 2*(k+2)≤m) : k+2≤(side K.part c).card := by
  have a := size_sum K.part c
  have b := K.equalSizes c
  omega

private theorem apart {n : Nat} {G : Graph n} (K : Cut G) (c : Bool) :
    Disjoint (side K.part c) (side K.part (!c)) := by
  apply Finset.disjoint_left.mpr
  intro z h k
  have eq := ((member K.part c z).mp h).symm.trans ((member K.part (!c) z).mp k)
  cases c <;> contradiction

private def solo {n : Nat} (G : Graph n) (x : Fin n) : On (relation G) 0 x x {x} :=
  ⟨⟨fun _=>x,fun i j _=>(Fin.eq_zero i).trans (Fin.eq_zero j).symm,rfl,rfl,fun i=>Fin.elim0 i⟩,fun _=>rfl⟩

theorem close_opposite {n m k : Nat} (G : Graph n) (E : Fin m↪Fin n)
    (K : Cut (G.induced E E.injective)) (fuel : 1≤k) (size : 2*(k+2)≤m) (c : Bool) (z : Fin n) (fresh : z∉Set.range E)
    (x y : Fin m) (hx : x∈side K.part c) (hy : y∈side K.part (!c))
    (first : (relation G).Adj z (E x)) (last : (relation G).Adj z (E y)) :
    G.ContainsCycle (2*k+5) := by
  let H := G.induced E E.injective
  have enough := supply K c size
  obtain ⟨p⟩ := OddHFSCutPaths.opposite (k:=k+1) H (side K.part c) (side K.part (!c))
    (apart K c) (by omega) enough (K.equalSizes c) (K.credit c) x y hx hy
  let P : On (relation G) (2*(k+1)+1) (E x) (E y) (Set.range E) :=
    ⟨RamseyC9.Graph.SimplePath.liftInduced E E.injective p,fun i=>⟨p.vertex i,rfl⟩⟩
  have apart : Disjoint (Set.range E) ({z} : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun _ member eq=>fresh (eq ▸ member))
  exact closes G (connect P (solo G z) apart ((relation G).symmetric last)) first

theorem close_same {n m k : Nat} (G : Graph n) (E : Fin m↪Fin n)
    (K : Cut (G.induced E E.injective)) (fuel : 1≤k) (size : 2*(k+2)≤m) (c : Bool)
    (a b : Fin n) (awayA : a∉Set.range E) (awayB : b∉Set.range E)
    (ab : (relation G).Adj a b)
    (x y : Fin m) (hx : x∈side K.part c) (hy : y∈side K.part c) (ne : x≠y)
    (first : (relation G).Adj a (E x)) (last : (relation G).Adj b (E y)) :
    G.ContainsCycle (2*k+5) := by
  let H := G.induced E E.injective
  obtain ⟨p⟩ := OddHFSCutPaths.same (q:=k) H (side K.part c) (side K.part (!c))
    (apart K c) fuel (supply K c size) (K.equalSizes c) (K.credit c) x y hx hy ne
  let P : On (relation G) (2*k+2) (E x) (E y) (Set.range E) :=
    ⟨RamseyC9.Graph.SimplePath.liftInduced E E.injective p,fun i=>⟨p.vertex i,rfl⟩⟩
  have firstDisjoint : Disjoint (Set.range E) ({b} : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun _ member eq=>awayB (eq ▸ member))
  let Q := connect P (solo G b) firstDisjoint ((relation G).symmetric last)
  have secondDisjoint : Disjoint (Set.range E∪({b} : Set (Fin n))) ({a} : Set (Fin n)) := by
    apply Set.disjoint_left.mpr
    rintro u (mem|isB) isA
    · exact awayA (isA ▸ mem)
    exact (relation G).loopless a ((isA.symm.trans isB) ▸ ab)
  exact closes G (connect Q (solo G a) secondDisjoint ((relation G).symmetric ab)) first

theorem one {n m k : Nat} (G : Graph n) (E : Fin m↪Fin n) (v : Fin n)
    (image : ∀ x,x∈Set.range E↔x≠v) (nonbip : ¬(relation G).Bipartite)
    (K : Cut (G.induced E E.injective)) (fuel : 1≤k) (size : 2*(k+2)≤m) : G.ContainsCycle (2*k+5) := by
  obtain ⟨x,hx,one⟩ := OddHFSColourDelete.colour_delete
    G E v image nonbip K.part K.proper false
  obtain ⟨y,hy,two⟩ := OddHFSColourDelete.colour_delete
    G E v image nonbip K.part K.proper true
  exact close_opposite G E K fuel size false v (fun mem=>(image v).mp mem rfl) x y hx hy one two

theorem two {n k : Nat} (G : Graph n) (room : 16≤n) (P : Two G)
    (odd : ¬(relation G).Bipartite)
    (K : Cut (G.induced P.retained.vertices P.retained.vertices.injective))
    (fuel : 1≤k) (size : 2*(k+2)≤n-2) : G.ContainsCycle (2*k+5) := by
  classical
  let H := relation G
  let E := P.retained.vertices
  let a := P.first
  let b := P.second
  let sees (u : Fin n) (c : Bool) : Prop := ∃ i∈side K.part c,H.Adj u (E i)
  have closeAcross (u : Fin n) (out : u∉Set.range E) (left : sees u false) (right : sees u true) :
      G.ContainsCycle (2*k+5) := by
    obtain ⟨i,hi,p⟩ := left
    obtain ⟨j,hj,q⟩ := right
    exact close_opposite G E K fuel size false u out i j hi hj p q
  by_cases firstBoth : sees a false ∧ sees a true
  · exact closeAcross a P.freshFirst firstBoth.1 firstBoth.2
  by_cases secondBoth : sees b false ∧ sees b true
  · exact closeAcross b P.freshSecond secondBoth.1 secondBoth.2
  have compatible (c : Bool) : ¬(¬sees a c ∧ ¬sees b (!c)) := fun nomem=>
    odd ((oddHFSPairRemainder% Erdos556External.C13HamiltonianPairRemainder.extend) G (by omega) P K c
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
  · exact close_same G E K fuel size c a b P.freshFirst P.freshSecond P.edge x y hx hy different ax by_
  have eq : x=y := Classical.byContradiction different
  subst y
  have hitB : sees b c := ⟨x,hy,by_⟩
  by_cases alternative : ∃ i∈side K.part c, i≠x ∧ H.Adj a (E i)
  · obtain ⟨i,hi,ne,attached⟩ := alternative
    exact close_same G E K fuel size c a b P.freshFirst P.freshSecond P.edge i x hi hx ne attached by_
  by_cases alternativeB : ∃ i∈side K.part c, i≠x ∧ H.Adj b (E i)
  · obtain ⟨i,hi,ne,attached⟩ := alternativeB
    exact close_same G E K fuel size c a b P.freshFirst P.freshSecond P.edge x i hx hi ne.symm ax attached
  have cheap (u : Fin n) (only : ¬(sees u false ∧ sees u true)) (hit : sees u c)
      (unique : ¬∃ i∈side K.part c,i≠x ∧ H.Adj u (E i))
      (which : u=P.first ∨ u=P.second) : H.degreeIn (List.finRange n) u≤2 := by
    have total := (oddHFSPairRemainder% Erdos556External.C13HamiltonianPairRemainder.outside_degree) G (by omega) P u which
    change H.degreeIn (List.finRange n) u=1+H.degreeIn ((List.finRange (n-2)).map E) u at total
    have single : ∀ i,H.Adj u (E i) → i=x := by
      intro i edge
      exact Classical.byContradiction (fun ne=>unique ⟨i,samePart only hit i edge,ne,edge⟩)
    have bound : (H.degreeIn ((List.finRange (n-2)).map E) u)≤1 := by
      have count := (oddHFSOriginalPair% Erdos556External.C13HamiltonianOutsidePair.degree) G P.retained u
      change H.degreeIn ((List.finRange (n-2)).map E) u=_ at count
      rw [count]
      have sub : (oddHFSOriginalPair% Erdos556External.C13HamiltonianOutsidePair.touches) G P.retained u⊆{x} := by
        intro i hi
        have edge := (oddHFSOriginalPair% Erdos556External.C13HamiltonianOutsidePair.contact).mp hi
        exact Finset.mem_singleton.mpr (single i edge)
      exact (Finset.card_le_card sub).trans (by simp)
    omega
  have lowA := cheap a firstBoth hitA alternative (Or.inl rfl)
  have lowB := cheap b secondBoth hitB alternativeB (Or.inr rfl)
  have lower := P.lower
  change n-3≤H.degreeIn (List.finRange n) a+H.degreeIn (List.finRange n) b at lower
  omega


#print axioms one
#print axioms two

end Erdos556External.OddHFSBipartiteRemainder
