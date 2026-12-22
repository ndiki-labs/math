module
import all C13CliqueTenForestComponents
import Mathlib.Tactic.FinCases

/-! Christian Hissibini, private. Sum the exterior forests by their
actual components and add the isolated vertices to either stable side. -/
namespace Erdos556External.C13CliqueTenForestBudget

open RamseyC12 C13CliqueRestrictedEar C13CliqueTenForest C13CliqueTenForestMarks
open C13CliqueTenForestComponents C13CliqueTenRowLedger
open C13CliqueTenLongPartition (cliqueSet exteriorSet outside_clique)
open C13PartitionEdgeLedger (directed)
open C13BipartiteBlock (StableCap)
open C12ShortCircumference (relation)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 10 ↪ Fin n}

abbrev Isolate (G : Graph n) (f : Fin 10 ↪ Fin n) (x : Vertex f) : Prop :=
  (vertices ((graph G f).connectedComponentMk x)).card=1

private theorem isolate_nonadjacent {x y : Vertex f} (xIsolated : Isolate G f x) :
    ¬(graph G f).Adj x y := by
  classical
  intro edge
  let C := (graph G f).connectedComponentMk x
  have hx : x∈vertices C := (memberOf C x).mpr rfl
  have hy : y∈vertices C :=
    (in_support C y).mpr (C.mem_supp_of_adj_mem_supp ((in_support C x).mp hx) edge)
  change (vertices C).card=1 at xIsolated
  have same := Finset.card_le_one.mp (show (vertices C).card≤1 by omega) x hx y hy
  exact edge.ne same

private theorem stable_sum (forest : (graph G f).IsAcyclic) (stable : StableCap (relation G) 20) :
    Fintype.card (Vertex f)+
      ((Finset.univ : Finset (Vertex f)).filter (fun x=>Isolate G f x)).card≤40 := by
  classical
  let colour := forest.coloringTwo
  let side (c : Fin 2) := (Finset.univ : Finset (Vertex f)).filter (fun x=>Isolate G f x ∨ colour x=c)
  let emb : Vertex f ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  have limit (c : Fin 2) : (side c).card≤20 := by
    have h := stable ((side c).map emb) (by
      intro x hx y hy edge
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
      have physical : (graph G f).Adj u v := edge
      obtain left|left := (Finset.mem_filter.mp hu).2
      · exact isolate_nonadjacent left physical
      obtain right|right := (Finset.mem_filter.mp hv).2
      · exact isolate_nonadjacent right physical.symm
      exact colour.valid physical (left.trans right.symm))
    simpa using h
  have point (x : Vertex f) :
      (if x∈side 0 then (1:Nat) else 0)+(if x∈side 1 then 1 else 0)=
        1+(if Isolate G f x then 1 else 0) := by
    by_cases lonely : Isolate G f x
    · have inSide (c : Fin 2) : x∈side c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl lonely⟩
      rw [ite_eq_left (inSide 0),ite_eq_left (inSide 1),ite_eq_left lonely]
    have colourCases : ∀ i : Fin 2,i=0 ∨ i=1 := by decide +kernel
    have sideColour (c : Fin 2) : x∈side c ↔ colour x=c := by
      exact ⟨fun h=>(Finset.mem_filter.mp h).2.resolve_left lonely,
        fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr h⟩⟩
    simp only [sideColour,ite_eq_right lonely]
    rcases colourCases (colour x) with h|h <;> simp [h]
  have sum : (∑ x : Vertex f,((if x∈side 0 then (1:Nat) else 0)+(if x∈side 1 then 1 else 0)))=
      ∑ x : Vertex f,(1+(if Isolate G f x then 1 else 0)) :=
    Finset.sum_congr rfl (fun x _=>point x)
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,
    Finset.card_univ,Nat.mul_one] at sum
  have identify (c : Fin 2) : (Finset.univ : Finset (Vertex f)).filter (fun x=>x∈side c)=side c := by
    ext x
    simp
  rw [identify,identify] at sum
  have left := limit 0
  have right := limit 1
  omega

private theorem component_sum (forest : (graph G f).IsAcyclic)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (noEleven : ForbidsEleven G)
    (avoid : ¬G.ContainsCycle 13) (noLong : ¬∃ k,2≤k ∧ Nonempty (Route G f k)) :
    (∑ x : Vertex f,(degree G f x+2*contacts G f x))≤
      14*Fintype.card (Vertex f)+
      4*((Finset.univ : Finset (Vertex f)).filter (fun x=>Isolate G f x)).card+10 := by
  classical
  let H := graph G f
  let parts := H.connectedComponentMk
  let : Fintype (Component G f) := Fintype.ofFinite _
  let singleton := ((Finset.univ : Finset (Vertex f)).filter (fun x=>Isolate G f x)).card
  let weight (x : Vertex f) := degree G f x+2*contacts G f x
  have fibre (C : Component G f) : (Finset.univ : Finset (Vertex f)).filter (fun x=>parts x=C)=vertices C := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (memberOf C x).symm
  have allWeights := Finset.sum_fiberwise (Finset.univ : Finset (Vertex f)) parts weight
  simp_rw [fibre] at allWeights
  have totals := Finset.sum_fiberwise (Finset.univ : Finset (Vertex f)) parts (fun _ : Vertex f=>(1:Nat))
  simp_rw [fibre,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,Finset.card_univ] at totals
  let solo (x : Vertex f) : Nat := if Isolate G f x then 1 else 0
  have isolated := Finset.sum_fiberwise (Finset.univ : Finset (Vertex f)) parts solo
  simp_rw [fibre] at isolated
  have each (C : Component G f) :
      (∑ x∈vertices C,solo x)=(if (vertices C).card=1 then 1 else 0) := by
    have eq : (∑ x∈vertices C,solo x)=∑ _x∈vertices C,if (vertices C).card=1 then (1:Nat) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      have atC : parts x=C := (memberOf C x).mp hx
      change (if (vertices (parts x)).card=1 then 1 else 0)=_
      rw [atC]
    rw [eq,Finset.sum_const,Nat.nsmul_eq_mul]
    split <;> simp_all
  simp_rw [each] at isolated
  have soleSum : (∑ x : Vertex f,solo x)=singleton := by
    unfold solo singleton
    rw [←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  rw [soleSum] at isolated
  let heavy := (Finset.univ : Finset (Component G f)).filter exceptional
  have one : heavy.card≤1 := by
    apply Finset.card_le_one.mpr
    intro C hc D hd
    by_contra separate
    exact exceptional_unique (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hd).2 separate clique avoid noLong
  have summed := Finset.sum_le_sum (s:=(Finset.univ : Finset (Component G f)))
    (fun C _=>component_charge forest C clique noEleven avoid noLong)
  change (∑ C,∑ x∈vertices C,weight x)≤∑ C : Component G f,
    (14*(vertices C).card+4*(if (vertices C).card=1 then 1 else 0)+10*(if exceptional C then 1 else 0)) at summed
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,
    allWeights,totals,isolated,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at summed
  change (∑ x,(degree G f x+2*contacts G f x))≤14*Fintype.card (Vertex f)+4*singleton+10*heavy.card at summed
  omega

theorem paid (forest : (graph G f).IsAcyclic) (stable : StableCap (relation G) 20)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (noEleven : ForbidsEleven G)
    (avoid : ¬G.ContainsCycle 13) (noLong : ¬∃ k,2≤k ∧ Nonempty (Route G f k)) :
    G.edgeCountIn (exteriorSet f).toList+directed G (exteriorSet f) (cliqueSet f)≤
      5*(exteriorSet f).card+85 := by
  classical
  let H := graph G f
  let K := cliqueSet f
  let R := exteriorSet f
  let emb : Vertex f ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  have cover : (Finset.univ : Finset (Vertex f)).map emb=R := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hx
      exact (outside_clique _).mpr v.property
    intro positive
    exact Finset.mem_map.mpr ⟨⟨x,(outside_clique x).mp positive⟩,Finset.mem_univ _,rfl⟩
  have near (x : Vertex f) : (H.neighborFinset x).map emb=row G R x.val := by
    ext y
    constructor
    · intro appearance
      obtain ⟨v,mem,rfl⟩ := Finset.mem_map.mp appearance
      exact Finset.mem_filter.mpr ⟨(outside_clique _).mpr v.property,
        (SimpleGraph.mem_neighborFinset H _ _).mp mem⟩
    intro h
    obtain ⟨mem,adj⟩ := Finset.mem_filter.mp h
    let v : Vertex f := ⟨y,(outside_clique y).mp mem⟩
    exact Finset.mem_map.mpr ⟨v,(SimpleGraph.mem_neighborFinset H _ _).mpr adj,rfl⟩
  have count (x : Vertex f) : degree G f x=(row G R x.val).card := by
    have eq := congrArg Finset.card (near x)
    rwa [Finset.card_map,SimpleGraph.card_neighborFinset_eq_degree] at eq
  have attaches (x : Vertex f) : contacts G f x=(row G K x.val).card :=
    (by_image G Finset.univ f x.val).symm
  have amount : Fintype.card (Vertex f)=R.card := by
    rw [←cover,Finset.card_map,Finset.card_univ]
  have full := component_sum forest clique noEleven avoid noLong
  simp_rw [count,attaches] at full
  have imageSum (weight : Fin n→Nat) : (∑ x : Vertex f,weight x.val)=∑ x∈R,weight x := by
    rw [←cover,Finset.sum_map]
    rfl
  rw [imageSum (fun x=>(row G R x).card+2*(row G K x).card),
    Finset.sum_add_distrib,←Finset.mul_sum,←directed_rows,←directed_rows,
    C13PartitionEdgeLedger.diagonal,amount] at full
  have sides := stable_sum forest stable
  rw [amount] at sides
  change G.edgeCountIn R.toList+directed G R K≤5*R.card+85
  omega

#print axioms stable_sum
#print axioms paid
end Erdos556External.C13CliqueTenForestBudget
