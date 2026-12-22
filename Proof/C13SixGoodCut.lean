module
import all C13SixDenseCutPaths

/-! Christian Hissibini, private. Select vertices by their defects in
the actual bipartite cut and construct short paths with prescribed ends. -/
namespace Erdos556External.C13SixGoodCut

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def defect {n : Nat} (G : Graph n) (B : Finset (Fin n)) (x : Fin n) : Nat :=
  B.card-(row G B x).card

def kept {n : Nat} (G : Graph n) (A B : Finset (Fin n)) (threshold : Nat) : Finset (Fin n) :=
  A.filter (fun x=>defect G B x≤threshold)

def totalDefect {n : Nat} (G : Graph n) (A B : Finset (Fin n)) : Nat :=
  A.card*B.card-directed G A B

private theorem defect_sum {n : Nat} (G : Graph n) (A B : Finset (Fin n)) :
    directed G A B+(∑ x∈A,defect G B x)=A.card*B.card := by
  rw [directed_rows,←Finset.sum_add_distrib]
  have each (x : Fin n) : (row G B x).card+defect G B x=B.card := by
    have fit : (row G B x).card≤B.card := Finset.card_le_card (Finset.filter_subset _ _)
    unfold defect
    omega
  rw [Finset.sum_congr rfl (fun x _=>each x),Finset.sum_const,Nat.nsmul_eq_mul]

theorem size {n : Nat} (G : Graph n) (A B : Finset (Fin n)) (t : Nat) :
    A.card-totalDefect G A B/(t+1)≤(kept G A B t).card := by
  classical
  let U := kept G A B t
  let D := A\U
  have sub : U⊆A := Finset.filter_subset _ _
  have debt (x : Fin n) (hx : x∈D) : t+1≤defect G B x := by
    obtain ⟨xA,notU⟩ := Finset.mem_sdiff.mp hx
    exact Nat.succ_le_of_lt (Nat.lt_of_not_ge (fun h=>notU (Finset.mem_filter.mpr ⟨xA,h⟩)))
  have missing := Finset.sum_le_sum (s:=D) debt
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at missing
  have cap := Finset.sum_le_sum_of_subset (f:=defect G B) (Finset.sdiff_subset : D⊆A)
  change (∑ x∈D,defect G B x)≤∑ x∈A,defect G B x at cap
  have tally := defect_sum G A B
  have bound : D.card*(t+1)≤totalDefect G A B := by unfold totalDefect;omega
  have recovered : D.card≤totalDefect G A B/(t+1) :=
    (Nat.le_div_iff_mul_le (by omega : 0<t+1)).mpr bound
  have count : D.card=A.card-U.card := Finset.card_sdiff_of_subset sub
  change A.card-totalDefect G A B/(t+1)≤U.card
  omega

private theorem common {n : Nat} (G : Graph n) (A B : Finset (Fin n)) (d : Nat)
    {x y : Fin n} (hx : x∈kept G A B d) (hy : y∈kept G A B d) :
    B.card-2*d≤(row G B x∩row G B y).card := by
  have stock := Finset.card_union_add_card_inter (row G B x) (row G B y)
  have fit := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    : row G B x∪row G B y⊆B)
  have yes := (Finset.mem_filter.mp hx).2
  have other := (Finset.mem_filter.mp hy).2
  unfold defect at yes other
  omega

private theorem degree_lower {n : Nat} (G : Graph n) {B T : Finset (Fin n)} (sub : T⊆B)
    {y : Fin n} : T.card-defect G B y≤(row G T y).card := by
  classical
  let D := B.filter (fun x=>¬G.adj y x=true)
  have eq := Finset.card_filter_add_card_filter_not (s:=B) (fun x=>G.adj y x=true)
  change (row G B y).card+D.card=B.card at eq
  have paid : (T.filter (fun x=>¬G.adj y x=true)).card≤D.card :=
    Finset.card_le_card (Finset.filter_subset_filter _ sub)
  have r := Finset.card_filter_add_card_filter_not (s:=T) (fun x=>G.adj y x=true)
  change (row G T y).card+_=T.card at r
  unfold defect
  omega

theorem even {n r : Nat} (G : Graph n) {A B : Finset (Fin n)} (apart : Disjoint A B)
    (t : Nat) (nonzero : 0<r) (room : r+1≤(kept G A B t).card)
    (balance : r≤B.card-2*t) {x y : Fin n}
    (hx : x∈kept G A B t) (hy : y∈kept G A B t) (unequal : x≠y) :
    Nonempty (On (relation G) (2*r) x y (↑(A∪B) : Set (Fin n))) := by
  have sub : kept G A B t⊆A := Finset.filter_subset _ _
  obtain ⟨P⟩ := C13SixDenseCutPaths.even_path G (kept G A B t) B
    (apart.mono sub (Finset.Subset.refl B)) nonzero room
    (fun x hx y hy _=>balance.trans (common G A B t hx hy)) hx hy unequal
  exact ⟨⟨P.path,fun i=>Finset.union_subset_union sub (Finset.Subset.refl B) (P.contained i)⟩⟩

theorem odd {n r : Nat} (G : Graph n) {A B : Finset (Fin n)} (apart : Disjoint A B)
    (t s : Nat) (nonzero : 0<r) (room : r+1≤(kept G A B t).card)
    (balance : r+1≤B.card-2*t) (collect : s+2≤(kept G A B t).card)
    {x y : Fin n} (hx : x∈kept G A B t) (hy : y∈kept G B A s) :
    Nonempty (On (relation G) (2*r+1) x y (↑(A∪B) : Set (Fin n))) := by
  have sub : kept G A B t⊆A := Finset.filter_subset _ _
  have paid : (kept G A B t).card-defect G A y≤(row G (kept G A B t) y).card := degree_lower G sub
  have bound := (Finset.mem_filter.mp hy).2
  have degree : 2≤(row G (kept G A B t) y).card := by omega
  obtain ⟨P⟩ := C13SixDenseCutPaths.odd_path G (kept G A B t) B
    (apart.mono sub (Finset.Subset.refl B)) nonzero room
    (fun x hx y hy _=>balance.trans (common G A B t hx hy)) hx (Finset.mem_of_mem_filter _ hy) degree
  exact ⟨⟨P.path,fun i=>Finset.union_subset_union sub (Finset.Subset.refl B) (P.contained i)⟩⟩

#print axioms even
#print axioms odd
end Erdos556External.C13SixGoodCut
