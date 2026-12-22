module
public meta import Lean.PrivateName
import all C13HamiltonianCutPaths
import all C13BrandtBipartiteDeletion
import all OddHFSColourDelete

/-! Christian Hissibini, private. A dense Hamiltonian bipartite
remainder has balanced shores. The prescribed paths live on the
same induced vertices, so adding the exterior edges closes C13. -/
namespace Erdos556External.C13HamiltonianBipartiteRemainder

open RamseyC12 C12RostaFrame C12ShortCircumference
open C13BipartiteDefects (side size_sum member oriented defects)
open C13HamiltonianCutPruning (holes)
open C13PathsOnDisjointSets (On connect closes)
open scoped BigOperators
set_option autoImplicit false

macro "brandRemainderFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BrandtBalancedRemainder name.getId))

macro "brandDeleteFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BrandtBipartiteDeletion name.getId))

macro "brandMissingFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13DefectPacking name.getId))

structure Cut {n : Nat} (G : Graph n) where
  part : Fin n→Bool
  proper : ∀ u v,(relation G).Adj u v → part u≠part v
  equalSizes : ∀ c : Bool,(side part c).card=(side part (!c)).card
  supply : ∀ c : Bool,6≤(side part c).card
  credit : ∀ c : Bool,(holes (relation G) (side part c) (side part (!c))).card+2≤(side part c).card

theorem cut {n : Nat} (G : Graph n) (room : 12≤n)
    (hamiltonian : G.ContainsCycle n) (bipartite : (relation G).Bipartite)
    (dense : (n-1)*(n-1)+4<4*G.edgeCount) : Nonempty (Cut G) := by
  classical
  obtain ⟨part,proper⟩ := bipartite
  obtain ⟨f,once,links⟩ := hamiltonian
  let R : Rim G n := ⟨⟨f,once⟩,links⟩
  have cap (c : Bool) : n≤2*(side part c).card :=
    ((brandDeleteFact% Erdos556External.C13BrandtBipartiteDeletion.bipartite_cycle_count)
      G part proper R c).2
  have count (c : Bool) : n=2*(side part c).card := by
    have a := cap c
    have b := cap (!c)
    have sum := size_sum part c
    omega
  have equalSizes (c : Bool) : (side part c).card=(side part (!c)).card := by
    have a := count c
    have b := count (!c)
    omega
  have supply (c : Bool) : 6≤(side part c).card := by have := count c;omega
  refine ⟨⟨part,proper,equalSizes,supply,?_⟩⟩
  intro c
  have each := oriented (relation G) part proper c
  rw [edge_count G] at each
  have projected : (holes (relation G) (side part c) (side part (!c))).card=
       ∑ x∈side part c,(defects (relation G) part c x).card :=
    (brandMissingFact% Erdos556External.C13DefectPacking.count_rows) (relation G) part c (side part c)
  rw [←projected] at each
  have cap : G.edgeCount≤(side part c).card*(side part (!c)).card := Nat.le.intro each
  have bound := (brandRemainderFact% Erdos556External.C13BrandtBalancedRemainder.deficit)
    (show 1≤n by omega) (size_sum part c) cap dense
  have diff : (side part c).card*(side part (!c)).card-G.edgeCount=
      (holes (relation G) (side part c) (side part (!c))).card := by omega
  rw [diff,←equalSizes c] at bound
  exact bound

private theorem apart {n : Nat} {G : Graph n} (K : Cut G) (c : Bool) :
    Disjoint (side K.part c) (side K.part (!c)) := by
  apply Finset.disjoint_left.mpr
  intro z h k
  have eq := ((member K.part c z).mp h).symm.trans ((member K.part (!c) z).mp k)
  cases c <;> contradiction

private def solo {n : Nat} (G : Graph n) (x : Fin n) : On (relation G) 0 x x {x} :=
  ⟨⟨fun _=>x,fun i j _=>(Fin.eq_zero i).trans (Fin.eq_zero j).symm,rfl,rfl,fun i=>Fin.elim0 i⟩,fun _=>rfl⟩

theorem close_opposite {n m : Nat} (G : Graph n) (E : Fin m↪Fin n)
    (K : Cut (G.induced E E.injective)) (c : Bool) (z : Fin n) (fresh : z∉Set.range E)
    (x y : Fin m) (hx : x∈side K.part c) (hy : y∈side K.part (!c))
    (first : (relation G).Adj z (E x)) (last : (relation G).Adj z (E y)) :
    G.ContainsCycle 13 := by
  let H := G.induced E E.injective
  obtain ⟨p⟩ := C13HamiltonianCutPaths.opposite H (side K.part c) (side K.part (!c))
    (apart K c) (K.supply c) (K.equalSizes c) (K.credit c) x y hx hy
  let P : On (relation G) 11 (E x) (E y) (Set.range E) :=
    ⟨RamseyC9.Graph.SimplePath.liftInduced E E.injective p,fun i=>⟨p.vertex i,rfl⟩⟩
  have apart : Disjoint (Set.range E) ({z} : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun _ member eq=>fresh (eq ▸ member))
  exact closes G (connect P (solo G z) apart ((relation G).symmetric last)) first

theorem close_same {n m : Nat} (G : Graph n) (E : Fin m↪Fin n)
    (K : Cut (G.induced E E.injective)) (c : Bool)
    (a b : Fin n) (awayA : a∉Set.range E) (awayB : b∉Set.range E)
    (ab : (relation G).Adj a b)
    (x y : Fin m) (hx : x∈side K.part c) (hy : y∈side K.part c) (ne : x≠y)
    (first : (relation G).Adj a (E x)) (last : (relation G).Adj b (E y)) :
    G.ContainsCycle 13 := by
  let H := G.induced E E.injective
  obtain ⟨p⟩ := C13HamiltonianCutPaths.same H (side K.part c) (side K.part (!c))
    (apart K c) (K.supply c) (K.equalSizes c) (K.credit c) x y hx hy ne
  let P : On (relation G) 10 (E x) (E y) (Set.range E) :=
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

theorem one {n m : Nat} (G : Graph n) (E : Fin m↪Fin n) (v : Fin n)
    (image : ∀ x,x∈Set.range E↔x≠v) (nonbip : ¬(relation G).Bipartite)
    (K : Cut (G.induced E E.injective)) : G.ContainsCycle 13 := by
  obtain ⟨x,hx,one⟩ := OddHFSColourDelete.colour_delete
    G E v image nonbip K.part K.proper false
  obtain ⟨y,hy,two⟩ := OddHFSColourDelete.colour_delete
    G E v image nonbip K.part K.proper true
  exact close_opposite G E K false v (fun mem=>(image v).mp mem rfl) x y hx hy one two

#print axioms cut
#print axioms one
#print axioms close_same
end Erdos556External.C13HamiltonianBipartiteRemainder
