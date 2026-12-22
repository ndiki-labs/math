module
import all C13ColourAfterOrder39

/-! Christian Hissibini, private. With three light vertices and almost
all cross-edges present, a short marked path extends to the forbidden
length through distinct universal neighbors. -/
namespace Erdos556External.C13SmallCliqueThreeLight

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13SmallCliqueMarkedBlocks (clique)
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open C13SixGoodCut (kept totalDefect)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n}

private theorem noTail {T : Triangular G} {k : Nat} (avoid : ¬G.ContainsCycle 13)
    (small : k ≤ 2) (enough : 12 ≤ clique T.a+(k+6))
    {U : Finset (Fin n)} (sub : U⊆marked T) (many : 6 ≤ U.card) (lSize : (light T).card=3)
    (complete : ∀ x∈U,row G (light T) x=light T)
    {x y : Fin n} (hy : y∈U) (P : On (relation G) k x y (↑(marked T) : Set (Fin n))) : False := by
  classical
  let H := marked T
  let L := light T
  let V : Fin (k+1) ↪ Fin n := ⟨P.path.vertex,P.path.injective⟩
  let used := Finset.univ.map V
  let A := U\used
  have aSub : A⊆U := Finset.sdiff_subset
  have usedSize : used.card=k+1 := by simp [used]
  have usedH : used⊆H := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact P.contained i
  have loss : (U∩used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
  have size := Finset.card_inter_add_card_sdiff U used
  change (U∩used).card+A.card=U.card at size
  have aSize : 3 ≤ A.card := by omega
  have lPos : 0 < L.card := by change 0 < (light T).card;omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp lPos
  have aH := aSub.trans sub
  have hl : Disjoint H L := Finset.disjoint_left.mpr (fun _ h l=>(Finset.mem_sdiff.mp l).2 h)
  have apart : Disjoint A L := hl.mono aH (Finset.Subset.refl L)
  have aRows (z : Fin n) (hz : z∈A) : row G L z=L := complete z (aSub hz)
  have vRows : row G A v=A := by
    ext z
    constructor
    · exact fun h=>(Finset.mem_filter.mp h).1
    intro h
    have edge := (Finset.mem_filter.mp ((aRows z h).symm ▸ hv)).2
    exact Finset.mem_filter.mpr ⟨h,(G.symm _ _).trans edge⟩
  obtain ⟨Q⟩ := C13SixDenseCutPaths.odd_path (r:=2) G A L apart (by decide) aSize
    (fun z hz w hw _=>by rw [aRows z hz,aRows w hw,Finset.inter_self];exact le_of_eq lSize.symm)
    hu hv (by rw [vRows];omega)
  let R : On (relation G) 5 v u (↑(A∪L) : Set (Fin n)) :=
    ⟨Q.path.reverse,fun i=>by simpa only [RamseyC9.Graph.SimplePath.reverse] using Q.contained i.rev⟩
  have separate : Disjoint (↑used : Set (Fin n)) (↑(A∪L) : Set (Fin n)) := by
    apply Set.disjoint_left.mpr
    intro z onLeft onRight
    rcases Finset.mem_union.mp onRight with onA|onL
    · exact (Finset.mem_sdiff.mp onA).2 onLeft
    exact Finset.disjoint_left.mp hl (usedH onLeft) onL
  let P' : On (relation G) k x y (↑used : Set (Fin n)) :=
    ⟨P.path,fun i=>Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have vRow : v∈row G L y := by
    rw [show row G L y=L from complete y hy]
    exact hv
  have link : G.adj y v=true := (Finset.mem_filter.mp vRow).2
  let E := connect P' R separate link
  have length : k+1+5=k+6 := by omega
  let supported : On (relation G) (k+1+5) x u (↑(used∪(A∪L)) : Set (Fin n)) :=
    ⟨E.path,fun i=>Finset.mem_union.mpr (E.contained i)⟩
  let path : On (relation G) (k+6) x u (↑(used∪(A∪L)) : Set (Fin n)) :=
    length ▸ supported
  have yMany := (Finset.mem_filter.mp (aH hu)).2
  have xMany := (Finset.mem_filter.mp (head_mem P)).2
  obtain ⟨c,d,ne,first,last⟩ := distinct_labels xMany (show 0 < (attachments G T.vertices u).card by omega)
  have hx (z : Fin n) (hz : z∈used∪(A∪L)) : z∈exterior T := by
    rcases Finset.mem_union.mp hz with p|r
    · exact (Finset.mem_filter.mp (usedH p)).1
    rcases Finset.mem_union.mp r with a|b
    · exact (Finset.mem_filter.mp (aH a)).1
    exact (Finset.mem_sdiff.mp b).1
  exact avoid (forbidden_length G T.vertices T.complete enough (by omega)
    ⟨x,u,c,d,ne,first,last,path.path,fun i=>
      (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique)
        (hx _ (path.contained i))⟩)

theorem paid (T : Triangular G) (avoid : ¬G.ContainsCycle 13) (mode : T.a=1 ∨ T.a=2)
    (room : 20 ≤ (marked T).card) (lSize : (light T).card=3)
    (defect : totalDefect G (marked T) (light T) ≤ 6) :
    G.edgeCountIn (marked T).toList ≤ (marked T).card+15 := by
  classical
  let H := marked T
  let L := light T
  let U := kept G H L 0
  let R := H\U
  have sub : U⊆H := Finset.filter_subset _ _
  have m := C13SixGoodCut.size G H L 0
  simp only [Nat.zero_add,Nat.div_one] at m
  change totalDefect G H L ≤ 6 at defect
  change 20 ≤ H.card at room
  have many : 6 ≤ U.card := by change H.card-totalDefect G H L ≤ U.card at m;omega
  have rSize : R.card ≤ 6 := by
    change H.card-totalDefect G H L ≤ U.card at m
    rw [show R.card=H.card-U.card from Finset.card_sdiff_of_subset sub]
    omega
  have complete (x : Fin n) (hx : x∈U) : row G L x=L := by
    have raw := (Finset.mem_filter.mp hx).2
    change L.card-(row G L x).card ≤ 0 at raw
    have s : row G L x⊆L := Finset.filter_subset _ _
    exact Finset.eq_of_subset_of_card_le s (by omega)
  have noTwo {y : Fin n} (yH : y∈H) (hit : 0 < (row G U y).card) : (row G H y).card ≤ 1 := by
    obtain ⟨u,hu⟩ := Finset.card_pos.mp hit
    obtain ⟨uU,yu⟩ := Finset.mem_filter.mp hu
    have uH := sub uU
    by_cases ofFour : T.a=1
    · by_contra! manyRow
      obtain ⟨z,hz,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({u} : Finset (Fin n)).card < (row G H y).card by rw [Finset.card_singleton];omega)
      obtain ⟨zH,yz⟩ := Finset.mem_filter.mp hz
      have point : On (relation G) 0 z z (↑H : Set (Fin n)) :=
        ⟨RamseyC9.Graph.SimplePath.single (relation G) z,fun _=>zH⟩
      have zy := (G.symm _ _).trans yz
      have zyNe : y≠z := by intro eq;simp [eq,G.loopless] at zy
      obtain ⟨first⟩ := (earOld% C13CliqueSevenMarkedEdges Erdos556External.C13CliqueSevenMarkedEdges.tip_new)
        point yH (by
          rintro ⟨i,eq⟩
          have base : point.path.vertex i=z := by
            have zero : i=0 := Fin.ext (by have := i.isLt;omega)
            have start : point.path.vertex 0=z := point.path.first
            rwa [zero]
          exact zyNe (eq.symm.trans base)) zy
      have fresh : u∉Set.range first.path.vertex := by
        rintro ⟨i,eq⟩
        have cases : i=0 ∨ i=Fin.last 1 := by fin_cases i <;> simp
        rcases cases with eqi|eqi
        · have e : first.path.vertex (0 : Fin 2)=z := first.path.first
          rw [eqi,e] at eq
          exact ne (Finset.mem_singleton.mpr eq)
        rw [eqi,first.path.last] at eq
        rw [eq,G.loopless] at yu
        cases yu
      obtain ⟨tail⟩ := (earOld% C13CliqueSevenMarkedEdges Erdos556External.C13CliqueSevenMarkedEdges.tip_new)
        first uH fresh yu
      exact noTail avoid (by decide : 2 ≤ 2) (by rw [ofFour];decide +kernel)
        sub many lSize complete uU tail
    have ofFive : T.a=2 := mode.resolve_left ofFour
    let point : On (relation G) 0 y y (↑H : Set (Fin n)) :=
      ⟨RamseyC9.Graph.SimplePath.single (relation G) y,fun _=>yH⟩
    have ne : u≠y := by intro e;rw [e,G.loopless] at yu;cases yu
    obtain ⟨tail⟩ := (earOld% C13CliqueSevenMarkedEdges Erdos556External.C13CliqueSevenMarkedEdges.tip_new)
      point uH (by rintro ⟨i,eq⟩;change y=u at eq;exact ne eq.symm) yu
    exact (noTail avoid (by decide : 1 ≤ 2) (by rw [ofFive];decide +kernel)
      sub many lSize complete uU tail).elim
  have bill : directed G H U ≤ H.card := by
    rw [directed_rows]
    have each (y : Fin n) (yH : y∈H) : (row G U y).card ≤ 1 := by
      by_cases has : 0 < (row G U y).card
      · have bound := noTwo yH has
        exact (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans bound
      omega
    simpa using Finset.sum_le_sum (s:=H) each
  have cover : U∪R=H := Finset.union_sdiff_of_subset sub
  have apart : Disjoint U R := Finset.disjoint_left.mpr (fun _ h m=>(Finset.mem_sdiff.mp m).2 h)
  have total := (liveEdgeSplit%) G U R apart
  rw [cover] at total
  have charge : directed G H U=2*G.edgeCountIn U.toList+directed G U R := by
    rw [←cover,directed_rows,Finset.sum_union apart,←directed_rows,←directed_rows,diagonal,symmetric G R U]
  have simple := C13CliqueNineShortBudget.edges_cap G R
  have table : ∀ i : Fin 7,(RamseyC9.edgePairs i.val).length ≤ 15 := by decide +kernel
  have cap := simple.trans (table ⟨R.card,by omega⟩)
  change G.edgeCountIn H.toList ≤ H.card+15
  clear * - bill total charge cap
  omega

#print axioms paid
end Erdos556External.C13SmallCliqueThreeLight
