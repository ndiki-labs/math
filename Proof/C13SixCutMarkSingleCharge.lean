module
public meta import Lean.PrivateName
import all C13SixCutMarkBound

/-! Christian Hissibini, private. Count each deficit between a marked vertex
and the opposite retained shore in one orientation. -/
namespace Erdos556External.C13SixCutMarkSingleCharge

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13SixGoodCut C13SixGoodCutContacts C13CliqueSixLongBudget
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

macro "oldMarkNeighbours%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixCutMarkBound
    `Erdos556External.C13SixCutMarkBound.no_distinct_neighbours))

def deficits {n : Nat} (G : Graph n) (A B : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (A ×ˢ B).filter (fun q=>¬G.adj q.1 q.2=true)

private theorem deficits_card {n : Nat} (G : Graph n) (A B : Finset (Fin n)) :
    (deficits G A B).card=∑ x∈A,defect G B x := by
  classical
  unfold deficits
  rw [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [←Finset.sum_filter,←Finset.card_eq_sum_ones]
  have eq := Finset.card_filter_add_card_filter_not (s:=B) (fun y=>G.adj x y=true)
  change (row G B x).card+_=B.card at eq
  change (B.filter fun y=>¬G.adj x y=true).card=defect G B x
  unfold defect
  omega

private theorem deficits_swap {n : Nat} (G : Graph n) (A B : Finset (Fin n)) :
    (deficits G A B).card=(deficits G B A).card := by
  classical
  apply Finset.card_bij (fun q _=>(q.2,q.1))
  · intro q hq
    obtain ⟨both,miss⟩ := Finset.mem_filter.mp hq
    obtain ⟨a,b⟩ := Finset.mem_product.mp both
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨b,a⟩,by simpa only [G.symm q.2 q.1] using miss⟩
  · intro q hq t ht eq
    exact Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq)
  intro q hq
  obtain ⟨both,miss⟩ := Finset.mem_filter.mp hq
  obtain ⟨b,a⟩ := Finset.mem_product.mp both
  have edge : ¬G.adj q.2 q.1=true := by
    rw [G.symm q.2 q.1]
    exact miss
  exact ⟨(q.2,q.1),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a,b⟩,edge⟩,rfl⟩

private theorem deficits_exact {n : Nat} (G : Graph n) (A B : Finset (Fin n)) :
    (deficits G A B).card=totalDefect G A B := by
  classical
  rw [deficits_card]
  have eq := (cutDefectSum%) G A B
  unfold totalDefect
  omega
variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

theorem paid {W S : Finset (Fin n)} (C : Cut G S) (sub : S⊆W)
    (M : Shortest G f 6) (long : 11≤M.length) (out : ∀ x∈W,x∉Set.range f)
    (clean : Disjoint (good C) (marked G f W)) {m : Nat}
    (left : m≤(kept G C.A C.B C.t).card) (right : m≤(kept G C.B C.A C.s).card) :
    ((marked G f W).card-(W.card-S.card)-1)*(m-1)≤totalDefect G C.A C.B := by
  classical
  let H := marked G f W
  let N := H∩S
  let T := N.filter (fun x=>(row G (good C) x).card≤1)
  let R := N.filter (fun x=>¬(row G (good C) x).card≤1)
  have missingOne : R.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨hxN,hxr⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyN,hyr⟩ := Finset.mem_filter.mp hy
    have hxH := (Finset.mem_inter.mp hxN).1
    have hyH := (Finset.mem_inter.mp hyN).1
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(row G (good C) y).card by omega)
    obtain ⟨u,hu,ne'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({v}:Finset (Fin n)).card<(row G (good C) x).card by simp;omega)
    obtain ⟨uGood,xu⟩ := Finset.mem_filter.mp hu
    obtain ⟨vGood,yv⟩ := Finset.mem_filter.mp hv
    exact (oldMarkNeighbours%) C sub M long out hxH hyH
      (fun h=>Finset.disjoint_left.mp clean h hxH) (fun h=>Finset.disjoint_left.mp clean h hyH)
      uGood vGood ne (by simpa using ne') xu yv
  have count : T.card+R.card=N.card := Finset.card_filter_add_card_filter_not
    (s:=N) (fun x=>(row G (good C) x).card≤1)
  have hW : H⊆W := Finset.filter_subset _ _
  have outside : H\S⊆W\S := Finset.sdiff_subset_sdiff_left S hW
  have nStock := Finset.card_le_card outside
  have split : (H\S).card=H.card-N.card := by rw [Finset.card_sdiff,Finset.inter_comm]
  have outsideStock : (W\S).card=W.card-S.card := Finset.card_sdiff_of_subset sub
  have lowerCount : H.card-(W.card-S.card)-1≤T.card := by omega
  let A := C.A
  let B := C.B
  have tSub : T⊆A∪B := by
    intro x hx
    have mem := (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).2
    rwa [C.cover]
  have countT : (T∩A).card+(T∩B).card=T.card := by
    rw [←Finset.card_union_of_disjoint (C.apart.mono Finset.inter_subset_right Finset.inter_subset_right),
      ←Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr tSub]
  let XA := kept G A B C.t
  let XB := kept G B A C.s
  let DA := deficits G (T∩A) XB
  let DB := deficits G XA (T∩B)
  let D := deficits G A B
  have rows (P : Finset (Fin n)) {Q : Finset (Fin n)}
      (goal : Q⊆good C) (qSize : m≤Q.card) :
      (T∩P).card*(m-1)≤(deficits G (T∩P) Q).card := by
    rw [deficits_card]
    have paid (x : Fin n) (hx : x∈T∩P) : m-1≤defect G Q x := by
      have small := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
      change (row G (good C) x).card≤1 at small
      have enough := Finset.card_le_card (Finset.filter_subset_filter (fun y=>G.adj x y=true) goal)
      change (row G Q x).card≤(row G (good C) x).card at enough
      unfold defect
      omega
    have sum := Finset.sum_le_sum (s:=T∩P) paid
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have payA : (T∩A).card*(m-1)≤DA.card := rows A Finset.subset_union_right right
  have payB : (T∩B).card*(m-1)≤DB.card := by
    rw [deficits_swap G XA (T∩B)]
    exact rows B Finset.subset_union_left left
  have sep : Disjoint DA DB := Finset.disjoint_left.mpr (by
    intro x hx hy
    have one := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    have two := (Finset.mem_product.mp (Finset.mem_filter.mp hy).1).1
    have mark := (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp one).1).1).1
    exact Finset.disjoint_left.mp clean (Finset.mem_union_left XB two) mark)
  have inc : DA∪DB⊆D := by
    intro q hq
    rcases Finset.mem_union.mp hq with h|h
    · obtain ⟨both,miss⟩ := Finset.mem_filter.mp h
      obtain ⟨a,b⟩ := Finset.mem_product.mp both
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_inter.mp a).2,Finset.mem_of_mem_filter _ b⟩,miss⟩
    obtain ⟨both,miss⟩ := Finset.mem_filter.mp h
    obtain ⟨a,b⟩ := Finset.mem_product.mp both
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_of_mem_filter _ a,(Finset.mem_inter.mp b).2⟩,miss⟩
  have fit := Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint sep,show D.card=totalDefect G A B from deficits_exact G A B] at fit
  calc
    _ ≤ T.card*(m-1) := Nat.mul_le_mul_right _ lowerCount
    _ = (T∩A).card*(m-1)+(T∩B).card*(m-1) := by rw [←countT,Nat.add_mul]
    _ ≤ _ := (Nat.add_le_add payA payB).trans fit

#print axioms paid
end Erdos556External.C13SixCutMarkSingleCharge
