module
public meta import Lean.PrivateName
import all C13Weak45Debt
import all C13ProjectedShore

/-! Christian Hissibini, private. In the sole exceptional bipartite exterior at
order forty-five, a discarded attachment can replace a missing retained one. -/
namespace Erdos556External.C13SinglePentagon45

open RamseyC12 C12RostaFrame C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side sideList member)
open C13TerminalMarking C13Weak45Debt
open C13TerminalSafe (Routes)
open C13TerminalCutNumbers (floorAt)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "weakPaid%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonResidualCut name.getId))

private theorem attached {n : Nat} (Z : Finset (Fin n)) (f : Fin n→Nat)
    (enough : 0<∑ i∈Z,f i) : ∃ x∈Z,0<f x := by
  by_contra! absent
  have zero := Finset.sum_eq_zero (s:=Z) (fun i hi=>Nat.eq_zero_of_le_zero (absent i hi))
  omega

private theorem from_one_side (G : Graph 45) (r : Rim G 5) (E : Exterior G r)
    (shorter : MissingShorterOdd G 5) (dense : floorAt 45≤G.edgeCount)
    (avoid : ¬G.ContainsCycle 13)
    (ledger : G.edgeCount≤5+(∑ i,E.contact i)+E.graph.edgeCount)
    (part : Fin (45-5)→Bool) (c : Bool)
    (proper : ∀ i j,(relation E.graph).Adj i j→part i≠part j)
    (aSize : (side part c).card=20) (bSize : (side part (!c)).card=20)
    (aCount : (weak (relation E.graph) part c 8).card=2)
    (bCount : (weak (relation E.graph) part (!c) 8).card=2)
    (uRoutes : Routes (relation E.graph) (retained (relation E.graph) part c 8) [5])
    (vRoutes : Routes (relation E.graph) (retained (relation E.graph) part (!c) 8) [5])
    (left : 0<∑ i∈retained (relation E.graph) part c 8,E.contact i) : False := by
  classical
  let Q := E.graph
  let H := relation Q
  let A := weak H part c 8
  let B := weak H part (!c) 8
  let U := retained H part c 8
  let V := retained H part (!c) 8
  let u := ∑ i∈U,E.contact i
  let v := ∑ i∈V,E.contact i
  let p := ∑ i∈A,E.contact i
  let q := ∑ i∈B,E.contact i
  have goU : U⊆side part c := retained_side H part c
  have goV : V⊆side part (!c) := retained_side H part (!c)
  have goB : B⊆side part (!c) := weak_side H part (!c)
  have uSize : U.card=18 := by rw [retained_card,aSize,aCount]
  have vSize : V.card=18 := by rw [retained_card,bSize,bCount]
  have eqEdges : H.edgeCount=Q.edgeCount := edge_count Q
  have opposite : Disjoint (side part c) (side part (!c)) := Finset.disjoint_left.mpr (by
    intro x hx hy
    have same := ((member part c x).mp hx).symm.trans ((member part (!c) x).mp hy)
    cases c <;> cases same)
  have covers : side part c∪side part (!c)=Finset.univ := by
    ext x
    cases h : part x <;> cases c <;> simp [h,member]
  have split : (∑ i,E.contact i)=p+u+(q+v) := by
    rw [←covers,Finset.sum_union opposite,←partition H part c,←partition H part (!c),
      Finset.sum_union (retained_weak H part c),Finset.sum_union (retained_weak H part (!c))]
  have contacts (d : Bool) (W : Finset (Fin (45-5))) (large : W.card=18) (routes : Routes H W [5]) :
      (∑ i∈W,E.contact i)≤18 := by
    let embed := Function.Embedding.refl (Fin (45-5))
    obtain ⟨_,_,_,cost⟩ := C13TerminalRimContacts.good_shore G r E embed (by decide)
      (by decide) (by decide) shorter avoid W (routes 5 List.mem_cons_self)
    change (∑ i∈W,E.contact i)≤W.card+(if W.card=1 then 1 else 0) at cost
    rwa [large,if_neg (by decide : (18 : Nat)≠1),Nat.add_zero] at cost
  have uCap : u≤18 := contacts c U uSize uRoutes
  have vCap : v≤18 := contacts (!c) V vSize vRoutes
  have small (Z : Finset (Fin (45-5))) (two : Z.card=2) : (∑ i∈Z,E.contact i)≤4 := by
    have est := Finset.sum_le_sum (s:=Z) (fun i _=>E.cap (by decide) (by decide) shorter i)
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul,two] using est
  have pCap : p≤4 := small A aCount
  have qCap : q≤4 := small B bCount
  have bill : G.edgeCount≤5+p+u+q+v+H.edgeCount := by
    rw [split,←eqEdges] at ledger
    omega
  have floor : 382≤G.edgeCount := dense
  have enough : 0<u := left
  obtain ⟨x,inU,hitX⟩ := attached U E.contact enough
  by_cases someV : 0<v
  · obtain ⟨y,inV,hitY⟩ := attached V E.contact someV
    have both : 333≤H.edgeCount := by omega
    have paid := C13PentagonCutDebt.account Q part c proper (by omega) (by omega)
    change Q.edgeCount+max (max (A.card*((side part (!c)).card-8+1)) (B.card*((side part c).card-8+1)))
      (A.card*((side part (!c)).card-8+1)+B.card*((side part c).card-8+1)-A.card*B.card)+U.card*V.card≤
      (side part c).card*(side part (!c)).card+
      (Q.induced (C13ProjectedCut.label (U∪V)) (C13ProjectedCut.label (U∪V)).injective).edgeCount at paid
    change A.card=2 at aCount
    change B.card=2 at bCount
    rw [aSize,bSize,aCount,bCount,←eqEdges] at paid
    have debt : U.card*V.card≤(Q.induced (C13ProjectedCut.label (U∪V))
        (C13ProjectedCut.label (U∪V)).injective).edgeCount+19 := by
      change H.edgeCount+48+U.card*V.card≤400+_ at paid
      omega
    have originalX : 8≤H.degreeIn (sideList part (!c)) x := (Finset.mem_filter.mp inU).2
    have originalY : 8≤H.degreeIn (sideList part c) y := by
      simpa only [Bool.not_not] using (Finset.mem_filter.mp inV).2
    have paidX := (weakPaid% Erdos556External.C13PentagonResidualCut.paid_on) Q part c x
    have paidY := (weakPaid% Erdos556External.C13PentagonResidualCut.paid_on) Q part (!c) y
    rw [Bool.not_not] at paidY
    change H.degreeIn (sideList part (!c)) x≤(V.filter (fun i=>Q.adj x i=true)).card+B.card at paidX
    change H.degreeIn (sideList part c) y≤(U.filter (fun i=>Q.adj y i=true)).card+A.card at paidY
    have xFloor : 5≤(V.filter (fun i=>Q.adj x i=true)).card := by omega
    have yFloor : 5≤(U.filter (fun i=>Q.adj y i=true)).card := by omega
    have paths := C13ProjectedCut19.paths Q part c proper U V goU goV
      (by omega) (by omega) debt inU inV xFloor yFloor
    exact avoid (C13PentagonAttachments.close G r E hitX hitY paths)
  have cutCap := C13Weak45Debt.cap H part c proper aSize bSize aCount bCount
  have goodEdges : 351≤H.edgeCount := by omega
  have bAttached : 0<q := by omega
  obtain ⟨y,inB,hitY⟩ := attached B E.contact bAttached
  have yDegree := C13Weak45Debt.weak_degree H part c proper aSize bSize aCount bCount goodEdges y inB
  have paidY := (weakPaid% Erdos556External.C13PentagonResidualCut.paid_on) Q part (!c) y
  rw [Bool.not_not] at paidY
  change H.degreeIn (sideList part c) y≤(U.filter (fun i=>Q.adj y i=true)).card+A.card at paidY
  change A.card=2 at aCount
  have yChoice : 2≤(U.filter (fun i=>Q.adj y i=true)).card := by omega
  let W := insert y V
  have yV : y∉V := fun same=>Finset.disjoint_left.mp (retained_weak H part (!c)) inB same
  have wSize : W.card=19 := by rw [Finset.card_insert_of_notMem yV,vSize]
  have wSide : W⊆side part (!c) := Finset.insert_subset_iff.mpr ⟨goB inB,goV⟩
  have rows (z : Fin (45-5)) (hz : z∈U) : W.card≤(W.filter (fun i=>Q.adj z i=true)).card+2 := by
    have nearly := C13Weak45Debt.dense_rows Q part c proper aSize bSize aCount bCount goodEdges z hz
    change V.card≤(V.filter (fun i=>Q.adj z i=true)).card+1 at nearly
    have monotone : (V.filter (fun i=>Q.adj z i=true)).card≤(W.filter (fun i=>Q.adj z i=true)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert y V))
    omega
  have paths := C13ProjectedShore.paths Q part c U W goU wSide (by omega) (by omega)
    rows inU (Finset.mem_insert_self _ _) yChoice
  exact avoid (C13PentagonAttachments.close G r E hitX hitY paths)

theorem closes (G : Graph 45) (r : Rim G 5) (E : Exterior G r)
    (shorter : MissingShorterOdd G 5) (dense : floorAt 45≤G.edgeCount)
    (stable : C13BipartiteBlock.StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13)
    (ledger : G.edgeCount≤5+(∑ i,E.contact i)+E.graph.edgeCount) :
    ¬(relation E.graph).Bipartite := by
  classical
  intro bipartite
  obtain ⟨part,c,proper,_,aSize,bSize,aCount,bCount,uRoutes,vRoutes⟩ :=
    C13SinglePentagonBipartite.exceptional G r E (by decide) (by decide) shorter dense stable avoid ledger bipartite
  let H := relation E.graph
  let U := retained H part c 8
  let V := retained H part (!c) 8
  by_cases positive : 0<∑ i∈U,E.contact i
  · exact from_one_side G r E shorter dense avoid ledger part c proper aSize bSize aCount bCount uRoutes vRoutes positive
  by_cases other : 0<∑ i∈V,E.contact i
  · exact from_one_side G r E shorter dense avoid ledger part (!c) proper bSize
      (by simpa only [Bool.not_not] using aSize) bCount (by simpa only [Bool.not_not] using aCount)
      vRoutes (by simpa only [Bool.not_not] using uRoutes) other
  have parts (x : Fin (45-5)) : x∈weak H part c 8∪weak H part (!c) 8 ∨ x∈U ∨ x∈V := by
    have both : x∈side part c ∨ x∈side part (!c) := by
      simp only [member]
      cases h : part x <;> cases c <;> simp [h]
    rcases both with onA|onB
    · rw [←partition H part c] at onA
      rcases Finset.mem_union.mp onA with weakX|retainedX
      · exact .inl (Finset.mem_union_left _ weakX)
      exact .inr (.inl retainedX)
    rw [←partition H part (!c)] at onB
    rcases Finset.mem_union.mp onB with weakX|retainedX
    · exact .inl (Finset.mem_union_right _ weakX)
    exact .inr (.inr retainedX)
  let D := weak H part c 8∪weak H part (!c) 8
  have dSize : D.card≤4 := (Finset.card_union_le _ _).trans (by rw [aCount,bCount])
  have silent (Z : Finset (Fin (45-5))) (h : ¬0<∑ i∈Z,E.contact i)
      (x : Fin (45-5)) (hx : x∈Z) : E.contact x=0 := by
    have le := Finset.single_le_sum (f:=E.contact) (fun i _=>Nat.zero_le (E.contact i)) hx
    omega
  have each (i : Fin (45-5)) : E.contact i≤if i∈D then 2 else 0 := by
    by_cases inside : i∈D
    · simpa [inside] using E.cap (by decide) (by decide) shorter i
    have quiet : E.contact i=0 := by
      rcases parts i with atD|atU|atV
      · exact (inside atD).elim
      · exact silent U positive i atU
      exact silent V other i atV
    simp [inside,quiet]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)
  rw [←Finset.sum_filter] at sum
  have d : (Finset.univ.filter (fun i=>i∈D))=D := by ext i; simp
  rw [d,Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have cap := C13Weak45Debt.cap H part c proper aSize bSize aCount bCount
  rw [edge_count] at cap
  have f : 382≤G.edgeCount := dense
  omega

set_option pp.fullNames true in
#check @closes
#print axioms closes

end Erdos556External.C13SinglePentagon45
