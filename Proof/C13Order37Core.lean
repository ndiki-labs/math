module
public meta import Lean.PrivateName
import all C13Order37SparseCut
import all C13BrandtOutsideDegree
import all C13ColourReductionAfter36

/-! Christian Hissibini, private. The order-37 nonbipartite branch.
The exact Hamiltonian statement still needed in Brandt's descent is
named in the type. The deletion and the closing 13-cycle are actual. -/
namespace Erdos556External.C13Order37Core

open RamseyC12 C12RostaFrame C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side size_sum member independent oriented defects)
open C13BipartiteBlock (StableCap)
open C13PathsOnDisjointSets (On connect closes)
open scoped BigOperators Classical
set_option autoImplicit false

macro "brandtCycleFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BrandtDescent name.getId))

macro "degreeFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BrandtOutsideDegree name.getId))

private theorem room {n : Nat} (G : Graph n) (dense : 6*(n-1)<G.edgeCount) :
    ∃ l,13≤l ∧ G.ContainsCycle l := by
  classical
  by_contra! absent
  let H := relation G
  obtain ⟨D⟩ := H.exists_blockDecomposition
  have perBlock (B : RamseyC9.VertexSubset n) (mem : B∈D.blocks) :
      (H.induced B.vertex).edgeCount≤6*(B.order-1) := by
    have small (s : Fin 13) : (RamseyC9.edgePairs s.val).length≤6*(s.val-1) := by
      have every : ∀ s : Fin 13,(RamseyC9.edgePairs s.val).length≤6*(s.val-1) := by decide +kernel
      exact every s
    by_cases size : B.order≤12
    · have bound : (H.induced B.vertex).edgeCount≤(RamseyC9.edgePairs B.order).length :=
        List.countP_le_length
      exact bound.trans (small ⟨B.order,by omega⟩)
    have connected := (D.connected B mem).resolve_left (by omega)
    have noLong : ¬(H.induced B.vertex).HasCycleAtLeast 13 := by
      rintro ⟨l,large,f,once,links⟩
      apply absent l large
      exact (C12RimSplice.exact_iff G).mp ⟨B.vertex∘f,B.injective.comp once,links⟩
    have intermediate := KopylovOdd.kopylov_odd (m:=6) _ (by decide)
      (by omega : 2*6+1≤B.order) connected noLong
    have a : (6 : Nat).choose 2=15 := by decide
    have b : (11 : Nat).choose 2=55 := by decide
    simp only [a,b] at intermediate
    omega
  have found : (D.blocks.map (fun B=>(H.induced B.vertex).edgeCount)).sum ≤
      (D.blocks.map (fun B=>6*(B.order-1))).sum := by
    apply List.sum_le_sum
    exact fun B h=>perBlock B h
  have factor : ∀ B : List (RamseyC9.VertexSubset n),
      (B.map (fun b=>6*(b.order-1))).sum=6*(B.map (fun b=>b.order-1)).sum := by
    intro B
    induction B with
    | nil => simp
    | cons b rest ih =>
      simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
  rw [factor,←D.edge_sum,edge_count G] at found
  have cap := D.vertex_budget
  omega

private theorem colour_delete {n N : Nat} (G : Graph N) (E : Fin n ↪ Fin N) (v : Fin N)
    (range : ∀ x,x∈Set.range E ↔ x≠v) (nonbip : ¬(relation G).Bipartite)
    (part : Fin n→Bool) (proper : ∀ i j,(relation (G.induced E E.injective)).Adj i j→part i≠part j)
    (c : Bool) : ∃ x∈side part c,(relation G).Adj v (E x) := by
  classical
  by_contra! missing
  have locate (x : Fin N) (hx : x≠v) : ∃ i,E i=x := (range x).mpr hx
  let U (x : Fin N) := if hx : x=v then c else part (Classical.choose (locate x hx))
  have centre : U v=c := dite_eq_left rfl
  have labels (i : Fin n) : U (E i)=part i := by
    have away : E i≠v := (range _).mp ⟨i,rfl⟩
    dsimp [U]
    rw [dite_eq_right away]
    exact congrArg part (E.injective (Classical.choose_spec (locate (E i) away)))
  apply nonbip ⟨U,?_⟩
  intro x y e equal
  by_cases xv : x=v
  · subst x
    have yv : y≠v := fun h=>(relation G).loopless v (h ▸ e)
    obtain ⟨i,rfl⟩ := locate y yv
    rw [centre,labels] at equal
    exact missing i ((member part c i).mpr equal.symm) e
  obtain ⟨i,rfl⟩ := locate x xv
  by_cases yv : y=v
  · subst y
    rw [centre,labels] at equal
    exact missing i ((member part c i).mpr equal) ((relation G).symmetric e)
  obtain ⟨j,rfl⟩ := locate y yv
  rw [labels,labels] at equal
  exact proper i j e equal

private theorem size_and_floor (H : Graph 36) (part : Fin 36→Bool)
    (proper : ∀ x y,(relation H).Adj x y→part x≠part y)
    (stable : StableCap (relation H) 20) (dense : 308≤H.edgeCount) (c : Bool) :
    16≤(side part c).card ∧ 16≤(side part (!c)).card ∧
      (side part c).card*(side part (!c)).card≤(relation H).edgeCount+16 ∧
      ∀ x∈side part c,2≤((side part (!c)).filter ((relation H).Adj x)).card := by
  classical
  let a := (side part c).card
  let b := (side part (!c)).card
  have sa : a≤20 := stable _ (independent _ part proper c)
  have sb : b≤20 := stable _ (independent _ part proper (!c))
  have total : a+b=36 := size_sum part c
  have aMin : 16≤a := by omega
  have bMin : 16≤b := by omega
  have audit : ∀ (i : Fin 37), (16 ≤ i.val) → (i.val ≤ 20) →
      i.val*(36-i.val)≤324 ∧
      ((308 ≤ i.val*(36-i.val)) → i.val*(36-i.val)+2≤308+(36-i.val)) := by decide +kernel
  have checks := audit ⟨a,by omega⟩ aMin sa
  change a*(36-a)≤324 ∧ (308≤a*(36-a)→a*(36-a)+2≤308+(36-a)) at checks
  rw [show 36-a=b by omega] at checks
  have denseH : 308≤(relation H).edgeCount := by rwa [edge_count H]
  have exact := oriented (relation H) part proper c
  change (relation H).edgeCount+_ =a*b at exact
  have ceiling : (side part c).card*(side part (!c)).card≤324 := checks.1
  have margin : (side part c).card*(side part (!c)).card≤(relation H).edgeCount+16 := by omega
  refine ⟨aMin,bMin,margin,?_⟩
  intro x hx
  have row := Finset.single_le_sum (s:=side part c)
    (f:=fun y => (defects (relation H) part c y).card) (fun j hj=>Nat.zero_le _) hx
  have sideCount : ((side part (!c)).filter ((relation H).Adj x)).card+(defects (relation H) part c x).card=b :=
    Finset.card_filter_add_card_filter_not ..
  have bound := checks.2 (by omega)
  omega

theorem excludes (hamiltonian : C13BrandtDescent.HamiltonianInput)
    (G : Graph 37) (dense : 325≤G.edgeCount) (nonbip : ¬(relation G).Bipartite)
    (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13) : False := by
  classical
  have size : G.edgeCount≤325 := by
    by_contra! bigger
    exact avoid (C13BrandtOutsideDegree.exact hamiltonian G (by decide) (by decide) nonbip
      (by omega) (room G (by omega)))
  have hasLow : ∃ v : Fin 37,G.degreeIn (List.finRange 37) v≤17 := by
    by_contra! none
    let H := relation G
    have sum := H.degree_sum (List.finRange 37)
    rw [H.edgeCountIn_finRange,edge_count G] at sum
    have point (x : Fin 37) : H.degreeIn (List.finRange 37) x=G.degreeIn (List.finRange 37) x :=
      (degreeFact% Erdos556External.C13BrandtOutsideDegree.degree_eq) G x
    have lower : 37*18≤((List.finRange 37).map (H.degreeIn (List.finRange 37))).sum := by
      have rows : ∀ x∈List.finRange 37,(fun _ : Fin 37=>18) x≤H.degreeIn (List.finRange 37) x := by
        intro x _
        rw [point]
        exact none x
      have paid := List.sum_le_sum rows
      have eq : ((List.finRange 37).map (fun _=>18)).sum=37*18 := by decide +kernel
      rw [eq] at paid
      exact paid
    omega
  obtain ⟨v,low⟩ := hasLow
  let U := (Finset.univ : Finset (Fin 37)).erase v
  have uSize : Fintype.card ↥U=36 := by rw [Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ];decide
  let e : Fin 36 ≃ ↥U := (finCongr uSize.symm).trans (Fintype.equivFin _).symm
  let E : Fin 36 ↪ Fin 37 := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have range (x : Fin 37) : x∈Set.range E ↔ x≠v := by
    constructor
    · rintro ⟨i,rfl⟩
      exact (Finset.mem_erase.mp (e i).property).1
    intro hx
    exact ⟨e.symm ⟨x,Finset.mem_erase.mpr ⟨hx,Finset.mem_univ _⟩⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  let H := G.induced E E.injective
  have cost := (brandtCycleFact% Erdos556External.C13BrandtDescent.remove_edge_count) G v E range
  have hDense : 308≤H.edgeCount := by change _=H.edgeCount+_ at cost;omega
  have hBip : (relation H).Bipartite := by
    by_contra no
    obtain ⟨f,once,links⟩ := C13BrandtOutsideDegree.exact hamiltonian H (by decide) (by decide) no
      (by omega) (room H (by omega))
    exact avoid ⟨E∘f,E.injective.comp once,links⟩
  obtain ⟨part,proper⟩ := hBip
  have hStable : StableCap (relation H) 20 := by
    intro S independent
    have bound := stable (S.map E) (by
      intro u hu v hv edge
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
      exact independent i hi j hj edge)
    simpa only [Finset.card_map] using bound
  obtain ⟨x,hx,vx⟩ := colour_delete G E v range nonbip part proper false
  obtain ⟨y,hy,vy⟩ := colour_delete G E v range nonbip part proper true
  have left := size_and_floor H part proper hStable hDense false
  have right := size_and_floor H part proper hStable hDense true
  obtain ⟨p⟩ := C13Order37SparseCut.prescribed (relation H) part false proper left.2.2.1 left.1 left.2.1 x y hx hy
    (left.2.2.2 x hx) (right.2.2.2 y hy)
  let P : On (relation G) 11 (E x) (E y) (Set.range E) :=
    ⟨RamseyC9.Graph.SimplePath.liftInduced E E.injective p,fun i=>⟨p.vertex i,rfl⟩⟩
  let Q : On (relation G) 0 v v {v} :=
    ⟨⟨fun _=>v,fun i j _=>(Fin.eq_zero i).trans (Fin.eq_zero j).symm,rfl,rfl,
      fun i=>Fin.elim0 i⟩,fun _=>rfl⟩
  have apart : Disjoint (Set.range E) ({v} : Set (Fin 37)) :=
    Set.disjoint_left.mpr (fun u hu eq=>(range u).mp hu eq)
  exact avoid (closes G (connect P Q apart ((relation G).symmetric vy)) vx)

#print axioms excludes
end Erdos556External.C13Order37Core
