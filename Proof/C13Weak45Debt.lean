module
public meta import Lean.PrivateName
import all C13SinglePentagonBipartite

/-! Christian Hissibini, private. Charge the four discarded rows and columns at
order forty-five to distinct missing edges in the original bipartite graph. -/
namespace Erdos556External.C13Weak45Debt

open RamseyC9 C13BipartiteDefects C13TerminalMarking
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "weakRowTotal%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

theorem retained_side {n : Nat} (H : Graph n) (part : Fin n→Bool) (c : Bool) :
    retained H part c 8⊆side part c :=
  Finset.filter_subset _ _

theorem weak_side {n : Nat} (H : Graph n) (part : Fin n→Bool) (c : Bool) :
    weak H part c 8⊆side part c :=
  Finset.filter_subset _ _

theorem retained_weak {n : Nat} (H : Graph n) (part : Fin n→Bool) (c : Bool) :
    Disjoint (weak H part c 8) (retained H part c 8) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact Nat.not_le_of_lt (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

theorem partition {n : Nat} (H : Graph n) (part : Fin n→Bool) (c : Bool) :
    weak H part c 8∪retained H part c 8=side part c := by
  classical
  ext x
  by_cases h : H.degreeIn (sideList part (!c)) x<8
  · simp [weak,retained,h,Nat.not_le_of_lt h]
  simp [weak,retained,h,Nat.le_of_not_gt h]

private theorem cost {n : Nat} (H : Graph n) (part : Fin n→Bool) (c : Bool)
    (size : (side part (!c)).card=20) {x : Fin n} (weakX : x∈weak H part c 8) :
    13≤(defects H part c x).card := by
  have total := (weakRowTotal% Erdos556External.C13BipartiteDefects.row_total) H part c x
  have few := (Finset.mem_filter.mp weakX).2
  omega

private theorem ledger {n : Nat} (H : Graph n) (part : Fin n→Bool) (c : Bool)
    (proper : ∀ i j,H.Adj i j→part i≠part j)
    (sizeA : (side part c).card=20) (sizeB : (side part (!c)).card=20)
    (countA : (weak H part c 8).card=2) (countB : (weak H part (!c) 8).card=2) :
    let A := weak H part c 8
    let B := weak H part (!c) 8
    let U := retained H part c 8
    let V := retained H part (!c) 8
    (26≤∑ x∈A,(defects H part c x).card) ∧
    (26≤∑ y∈B,(defects H part (!c) y).card) ∧
    ∀ X⊆U,∀ Y⊆V,(∀ x∈X,∀ y∈Y,¬H.Adj x y) →
      H.edgeCount+(∑ x∈A,(defects H part c x).card)+(∑ y∈B,(defects H part (!c) y).card)+
        X.card*Y.card≤404 := by
  intro A B U V
  have a := Finset.sum_le_sum (s:=A) (fun _ hx=>cost H part c sizeB hx)
  have b := Finset.sum_le_sum (s:=B) (fun _ hy=>cost H part (!c) (by rwa [Bool.not_not]) hy)
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at a b
  change A.card=2 at countA
  change B.card=2 at countB
  rw [countA] at a
  rw [countB] at b
  refine ⟨a,b,?_⟩
  intro X inX Y inY noEdge
  have bill := C13DefectPacking.pays H part proper c A B X Y (weak_side H part c) (weak_side H part (!c))
    (inX.trans (retained_side H part c)) (inY.trans (retained_side H part (!c)))
    ((retained_weak H part c).mono_right inX) ((retained_weak H part (!c)).mono_right inY) noEdge
  rw [sizeA,sizeB,countA,countB] at bill
  exact bill

theorem cap {n : Nat} (H : Graph n) (part : Fin n→Bool) (c : Bool)
    (proper : ∀ i j,H.Adj i j→part i≠part j)
    (sizeA : (side part c).card=20) (sizeB : (side part (!c)).card=20)
    (countA : (weak H part c 8).card=2) (countB : (weak H part (!c) 8).card=2) :
    H.edgeCount≤352 := by
  obtain ⟨a,b,all⟩ := ledger H part c proper sizeA sizeB countA countB
  have zero := all ∅ (Finset.empty_subset _) ∅ (Finset.empty_subset _) (by simp)
  omega

theorem dense_rows {n : Nat} (G : RamseyC12.Graph n) (part : Fin n→Bool) (c : Bool)
    : let H := C12ShortCircumference.relation G
    (∀ i j,H.Adj i j→part i≠part j) →
    (side part c).card=20 → (side part (!c)).card=20 →
    (weak H part c 8).card=2 → (weak H part (!c) 8).card=2 →
    351≤H.edgeCount →
    let U := retained H part c 8
    let V := retained H part (!c) 8
    ∀ x∈U,V.card≤(V.filter (fun y=>G.adj x y=true)).card+1 := by
  classical
  intro H proper sizeA sizeB countA countB enough U V x inU
  let Y := V.filter (fun y=>¬G.adj x y=true)
  let X : Finset (Fin n) := {x}
  have xIncluded : X⊆U := Finset.singleton_subset_iff.mpr inU
  have yIncluded : Y⊆V := Finset.filter_subset _ _
  have cross (u : Fin n) (hu : u∈X) (v : Fin n) (hv : v∈Y) : ¬H.Adj u v :=
    (Finset.mem_singleton.mp hu).symm ▸ (Finset.mem_filter.mp hv).2
  obtain ⟨a,b,all⟩ := ledger H part c proper sizeA sizeB countA countB
  have limit := all X xIncluded Y yIncluded cross
  rw [show X.card=1 by simp [X],Nat.one_mul] at limit
  have total := Finset.card_filter_add_card_filter_not (s:=V) (p:=fun y=>G.adj x y=true)
  change (V.filter (fun y=>G.adj x y=true)).card+Y.card=V.card at total
  omega

theorem weak_degree {n : Nat} (H : Graph n) (part : Fin n→Bool) (c : Bool)
    (proper : ∀ i j,H.Adj i j→part i≠part j)
    (sizeA : (side part c).card=20) (sizeB : (side part (!c)).card=20)
    (countA : (weak H part c 8).card=2) (countB : (weak H part (!c) 8).card=2)
    (enough : 351≤H.edgeCount) :
    ∀ y∈weak H part (!c) 8,6≤H.degreeIn (sideList part c) y := by
  classical
  intro y inB
  let B := weak H part (!c) 8
  have yB : y∈B := inB
  change B.card=2 at countB
  obtain ⟨z,zB,distinct⟩ := Finset.exists_mem_ne (by omega : 1<B.card) y
  have includePair : ({y,z} : Finset (Fin n))⊆B := by simp [Finset.insert_subset_iff,yB,zB]
  have same : ({y,z} : Finset (Fin n))=B :=
    Finset.eq_of_subset_of_card_le includePair (by rw [countB]; simp [Ne.symm distinct])
  have zCost := cost H part (!c) (by rwa [Bool.not_not]) zB
  have yBalance := (weakRowTotal% Erdos556External.C13BipartiteDefects.row_total) H part (!c) y
  rw [Bool.not_not,sizeA] at yBalance
  obtain ⟨a,_,all⟩ := ledger H part c proper sizeA sizeB countA countB
  have limit := all ∅ (Finset.empty_subset _) ∅ (Finset.empty_subset _) (by simp)
  change H.edgeCount+(∑ x∈weak H part c 8,(defects H part c x).card)+
    (∑ u∈B,(defects H part (!c) u).card)+0≤404 at limit
  rw [←same,Finset.sum_insert (by simpa only [Finset.mem_singleton] using Ne.symm distinct),Finset.sum_singleton] at limit
  omega

#print axioms cap
#print axioms dense_rows
#print axioms weak_degree

end Erdos556External.C13Weak45Debt
