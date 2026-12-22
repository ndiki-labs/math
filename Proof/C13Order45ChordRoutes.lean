module
import all C13Order45CommonAnchors

/-! Christian Hissibini, private. Realize every reflected path of the
line-and-chord motif by a simple path on the actual return vertices. -/
namespace Erdos556External.C13Order45ChordRoutes

open RamseyC12 C13PathsOnDisjointSets C13CliqueRestrictedEar
open C13ColourSmallCliqueReturns (Triangular)
open C12ShortCircumference (relation)
set_option autoImplicit false

def distance (i j : Nat) : Nat := max i j-min i j

private def interval {n : Nat} {G : Graph n} (T : Triangular G)
    (i j : Fin (T.route.length+1)) : Set (Fin n) :=
  {v | ∃ k : Fin (T.route.length+1), min i.val j.val≤k.val ∧ k.val≤max i.val j.val ∧
       T.route.route.path.vertex k=v}

private theorem lineOn {n : Nat} {G : Graph n} (T : Triangular G) (i j : Fin (T.route.length+1)) :
    Nonempty (On (relation G) (distance i.val j.val) (T.route.route.path.vertex i)
      (T.route.route.path.vertex j) (interval T i j)) := by
  let P := T.route.route.path
  by_cases forward : i.val≤j.val
  · let Q := segment P i j forward
    have eq : distance i.val j.val=j.val-i.val := by simp [distance,forward]
    rw [eq]
    refine ⟨⟨Q.path,?_⟩⟩
    intro k
    obtain ⟨l,lo,hi,vertex⟩ := Q.contained k
    exact ⟨l,by omega,by omega,vertex⟩
  have back : j.val ≤ i.val := by omega
  let Q := segment P j i back
  have eq : distance i.val j.val=i.val-j.val := by simp [distance,back]
  rw [eq]
  refine ⟨⟨Q.path.reverse,?_⟩⟩
  intro k
  obtain ⟨l,lo,hi,vertex⟩ := Q.contained (Fin.rev k)
  exact ⟨l,by omega,by omega,vertex⟩

theorem line {n : Nat} {G : Graph n} (T : Triangular G) (i j : Fin (T.route.length+1)) :
    Nonempty (On (relation G) (distance i.val j.val) (T.route.route.path.vertex i)
      (T.route.route.path.vertex j) (Set.range T.route.route.path.vertex)) := by
  obtain ⟨P⟩ := lineOn T i j
  refine ⟨P.path,fun k=>?_⟩
  obtain ⟨r,_,_,eq⟩ := P.contained k
  exact ⟨r,eq⟩

theorem bent {n : Nat} {G : Graph n} (T : Triangular G) (i a b j : Fin (T.route.length+1))
    (across : (relation G).Adj (T.route.route.path.vertex a) (T.route.route.path.vertex b))
    (nonoverlap : max i.val a.val<min b.val j.val ∨ max b.val j.val<min i.val a.val) :
    Nonempty (On (relation G) (distance i.val a.val+1+distance b.val j.val)
      (T.route.route.path.vertex i) (T.route.route.path.vertex j)
      (Set.range T.route.route.path.vertex)) := by
  obtain ⟨P⟩ := lineOn T i a
  obtain ⟨Q⟩ := lineOn T b j
  have different : Disjoint (interval T i a) (interval T b j) := by
    apply Set.disjoint_left.mpr
    intro z left right
    obtain ⟨r,rLow,rHigh,rEq⟩ := left
    obtain ⟨s,sLow,sHigh,sEq⟩ := right
    have same := congrArg Fin.val (T.route.route.path.injective (rEq.trans sEq.symm))
    rcases nonoverlap with first|second <;> omega
  let R := connect P Q different across
  refine ⟨R.path,fun k=>?_⟩
  rcases R.contained k with ⟨r,_,_,eq⟩|⟨r,_,_,eq⟩ <;> exact ⟨r,eq⟩

#print axioms line
#print axioms bent
end Erdos556External.C13Order45ChordRoutes
