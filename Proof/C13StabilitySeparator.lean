module
import all C13ContractionLoss
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Christian Hissibini, private. At the orders used by C13, if no BP2
contraction exists then a two-vertex cut cannot have three components.
This excludes the component-deletion alternative in the stability proof. -/
namespace Erdos556External.C13StabilitySeparator

open SimpleGraph
open scoped BigOperators
set_option autoImplicit false

private theorem degree_budget {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (part : V→Fin 4)
    (boundary : ((Finset.univ : Finset V).filter (fun x=>part x=0)).card=2)
    (locality : ∀ x y,G.Adj x y→part x=0 ∨ part y=0 ∨ part x=part y)
    {v : V} (none : part v≠0) :
    G.degree v≤((Finset.univ : Finset V).filter (fun x=>part x=part v)).card+1 := by
  let D := (Finset.univ : Finset V).filter (fun x=>part x=0)
  let S := (Finset.univ : Finset V).filter (fun x=>part x=part v)
  have self : v∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have sub : G.neighborFinset v⊆D ∪ S.erase v := by
    intro w mem
    have edge := (G.mem_neighborFinset v w).mp mem
    apply Finset.mem_union.mpr
    rcases (locality v w edge).resolve_left none with h|h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact Or.inr (Finset.mem_erase.mpr
      ⟨edge.ne.symm,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm⟩⟩)
  have a := Finset.card_le_card sub
  have b := Finset.card_union_le D (S.erase v)
  rw [G.card_neighborFinset_eq_degree] at a
  rw [Finset.card_erase_of_mem self] at b
  change D.card=2 at boundary
  have pos := Finset.card_pos.mpr ⟨v,self⟩
  change G.degree v≤S.card+1
  omega

private theorem sum_four (f : Fin 4→Nat) : (∑ i,f i)=f 0+f 1+f 2+f 3 := by
  have stock : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide +kernel
  rw [stock,Finset.sum_insert (by decide : (0 : Fin 4)∉({1,2,3} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (1 : Fin 4)∉({2,3} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (2 : Fin 4)∉({3} : Finset (Fin 4))),Finset.sum_singleton]
  omega

private theorem arithmetic {n a b c : Nat}
    (range : n≤19) (sum : a+b+c+2=n) (fa : 5≤a) (fb : 5≤b) (fc : 5≤c) :
    2*(n-1)+a*(a+1)+b*(b+1)+c*(c+1)≤2*(5*n-12) := by
  have ea : a=5 ∨ a=6 ∨ a=7 := by omega
  have eb : b=5 ∨ b=6 ∨ b=7 := by omega
  have ec : c=5 ∨ c=6 ∨ c=7 := by omega
  rcases ea with rfl|rfl|rfl <;> rcases eb with rfl|rfl|rfl <;> rcases ec with rfl|rfl|rfl
    <;> omega

theorem no_partition {V : Type*} [Fintype V] (G : SimpleGraph V)
    (high : Fintype.card V≤19) (dense : 5*Fintype.card V-12<G.edgeSet.ncard)
    (minDegree : ∀ v,6≤(G.neighborSet v).ncard)
    (part : V→Fin 4) (boundary : ({v : V | part v=0} : Set V).ncard=2)
    (nonempty : ∀ i,i≠0→∃ v,part v=i)
    (locality : ∀ x y,G.Adj x y→part x=0 ∨ part y=0 ∨ part x=part y) : False := by
  classical
  let S (i : Fin 4) := (Finset.univ : Finset V).filter (fun x=>part x=i)
  let c (i : Fin 4) := (S i).card
  let M (i : Fin 4) := if i=0 then Fintype.card V-1 else c i+1
  have cZero : c 0=2 := by
    rw [Set.ncard_eq_toFinset_card'] at boundary
    have setEqual : ({v : V | part v=0} : Set V).toFinset=S 0 := by ext v; simp [S]
    rwa [setEqual] at boundary
  have upper (v : V) : G.degree v≤M (part v) := by
    by_cases zero : part v=0
    · rw [zero]
      exact Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
    have h := degree_budget G part cZero locality zero
    simpa [M,zero,c,S] using h
  have cLow (i : Fin 4) (ne : i≠0) : 5≤c i := by
    obtain ⟨v,equal⟩ := nonempty i ne
    have up := upper v
    rw [equal,show M i=c i+1 by simp [M,ne]] at up
    have lo := minDegree v
    have same : (G.neighborSet v).ncard=G.degree v := (Set.ncard_eq_toFinset_card' _).trans
      (G.card_neighborFinset_eq_degree v)
    rw [same] at lo
    omega
  have all : (∑ i,c i)=Fintype.card V := by
    simpa [c,S] using Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset V) (Finset.univ : Finset (Fin 4)) part
  have total : c 1+c 2+c 3+2=Fintype.card V := by
    rw [sum_four,cZero] at all
    omega
  have hand := G.sum_degrees_eq_twice_card_edges
  have eCard : G.edgeFinset.card=G.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have bound : 2*G.edgeSet.ncard≤∑ v,M (part v) := by
    rw [←eCard,←hand]
    exact Finset.sum_le_sum (fun v _=>upper v)
  have masses : (∑ v,M (part v))=∑ i,c i*M i := by
    have fibre := Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset V)
      (Finset.univ : Finset (Fin 4)) part (fun v=>M (part v))
    rw [Finset.filter_true_of_mem (fun _ _=>Finset.mem_univ _)] at fibre
    rw [←fibre]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_const_nat
    intro v hv
    exact congrArg M (Finset.mem_filter.mp hv).2
  rw [masses] at bound
  have explode : (∑ i,c i*M i)=2*(Fintype.card V-1)+c 1*(c 1+1)+c 2*(c 2+1)+c 3*(c 3+1) := by
    rw [sum_four]
    simp [M,cZero,add_assoc]
  rw [explode] at bound
  have limit := arithmetic high total (cLow 1 (by decide)) (cLow 2 (by decide)) (cLow 3 (by decide))
  omega

abbrev AfterCut {V : Type*} (G : SimpleGraph V) (x y : V) :=
  G.induce (({x,y} : Set V)ᶜ)

theorem no_three_components_at_stop {V : Type*} [Fintype V] (G : SimpleGraph V)
    (low : 16≤Fintype.card V) (high : Fintype.card V≤19) (dense : 5*Fintype.card V-12<G.edgeSet.ncard)
    (deletion : ∀ z,(G.induce ({z}ᶜ : Set V)).Connected)
    (atStop : ∀ (u : V) (v : ↥({u}ᶜ : Set V)),G.Adj u v.val →
      ({w : V | G.Adj u w ∧ G.Adj v.val w} : Set V).ncard≤4 →
      ¬(∀ z : ↥({u}ᶜ : Set V),
        ((C13ContractibleEdge.contracted G u v).induce ({z}ᶜ : Set ↥({u}ᶜ : Set V))).Connected))
    (x y : V) (ne : x≠y)
    (a b c : ↥(({x,y} : Set V)ᶜ))
    (ab : (AfterCut G x y).connectedComponentMk a≠(AfterCut G x y).connectedComponentMk b)
    (ac : (AfterCut G x y).connectedComponentMk a≠(AfterCut G x y).connectedComponentMk c)
    (bc : (AfterCut G x y).connectedComponentMk b≠(AfterCut G x y).connectedComponentMk c) :
    False := by
  classical
  let D := ({x,y} : Set V)ᶜ
  let J := AfterCut G x y
  let f (v : D) : Fin 4 :=
    if J.connectedComponentMk v=J.connectedComponentMk a then 1 else
    if J.connectedComponentMk v=J.connectedComponentMk b then 2 else 3
  let part (v : V) : Fin 4 := if h : v∈D then f ⟨v,h⟩ else 0
  have fpos (w : D) : f w≠0 := by unfold f; split <;> (first | decide | (split <;> decide))
  have boundary : ({v : V | part v=0} : Set V)=({x,y} : Set V) := by
    ext v
    by_cases h : v∈D
    · exact iff_of_false (by simpa [part,h] using fpos ⟨v,h⟩) h
    have other : v∈({x,y} : Set V) := Set.notMem_compl_iff.mp h
    exact iff_of_true (by simp [part,h]) other
  have equation (w : D) : part w.val=f w := by
    unfold part
    rw [dite_eq_left w.property]
  have ba : J.connectedComponentMk b≠J.connectedComponentMk a := ab.symm
  have ca : J.connectedComponentMk c≠J.connectedComponentMk a := ac.symm
  have cb : J.connectedComponentMk c≠J.connectedComponentMk b := bc.symm
  have nonempty (i : Fin 4) (notZero : i≠0) : ∃ v,part v=i := by
    have opts : i=1 ∨ i=2 ∨ i=3 := by omega
    rcases opts with rfl|rfl|rfl
    · exact ⟨a.val,by rw [equation (a : D)]; unfold f; exact ite_eq_left rfl⟩
    · refine ⟨b.val,?_⟩
      rw [equation (b : D)]
      unfold f
      rw [ite_eq_right ba,ite_eq_left rfl]
    refine ⟨c.val,?_⟩
    rw [equation (c : D)]
    unfold f
    rw [ite_eq_right ca,ite_eq_right cb]
  have localRule (u v : V) (edge : G.Adj u v) :
      part u=0 ∨ part v=0 ∨ part u=part v := by
    by_cases hu : u∈D
    · by_cases hv : v∈D
      · have e : J.Adj ⟨u,hu⟩ ⟨v,hv⟩ := edge
        have eq := ConnectedComponent.connectedComponentMk_eq_of_adj e
        exact Or.inr (Or.inr (by simp only [part,dite_eq_left hu,dite_eq_left hv,f,eq]))
      exact Or.inr (Or.inl (by simp [part,hv]))
    exact Or.inl (by simp [part,hu])
  have minDegree (v : V) : 6≤(G.neighborSet v).ncard := by
    by_contra! weak
    obtain ⟨w,edge,small,conn⟩ := C13ContractibleEdge.admissible_of_low_degree G low deletion v (by omega)
    exact atStop v w edge small conn
  exact no_partition G high dense minDegree part (boundary ▸ Set.ncard_pair ne) nonempty localRule

#check no_three_components_at_stop
#print axioms no_three_components_at_stop

#print axioms no_partition
end Erdos556External.C13StabilitySeparator
