module
public meta import Lean.PrivateName
import all C13CliqueSixMarkedRim
import all C13CliqueSevenCircumference
import all C13ColourBlockFrontier

/-! Christian Hissibini, private. Charge the extra cost of an exterior
block of circumference nine or ten to its actual unmarked vertices.
The charge combines across the common articulation of a vertex split. -/
namespace Erdos556External.C13CliqueSixWeightedBlocks

open RamseyC9 C13CliqueSixMarkedRim
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "short6Block%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BlockDecomposition name.getId))

noncomputable def light {n : Nat} (mark : Fin n→Prop) : Finset (Fin n) :=
  Finset.univ.filter (fun x=>¬mark x)

private theorem light_count {n : Nat} (mark : Fin n→Prop) :
    (light mark).card+((Finset.univ : Finset (Fin n)).filter mark).card=n := by
  classical
  have eq := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin n))) mark
  have full : (Finset.univ : Finset (Fin n)).card=n := by simp
  change (Finset.univ.filter mark).card+(light mark).card=Finset.univ.card at eq
  omega

private theorem cycle_rim {n k : Nat} (G : Graph n) (w : Fin k→Fin n) (once : Function.Injective w)
    (edges : ∀ i,G.Adj (w i) (w (cycleStep i 1))) :
    ∃ R : Erdos556External.C12RostaFrame.Rim (C13ColourBlockFrontier.booleanView G) k,
      ∀ i,R.vertices i=w i := by
  refine ⟨⟨⟨w,once⟩,?_⟩,fun _=>rfl⟩
  intro i j h
  have next : cycleStep i 1=j := Fin.ext h.symm
  have edge := edges i
  rw [next] at edge
  change (C12ShortCircumference.relation (C13ColourBlockFrontier.booleanView G)).Adj (w i) (w j)
  rwa [C13ColourBlockFrontier.relation_view]

theorem few {n : Nat} (G : Graph n) (mark : Fin n→Prop) (free : Free G mark)
    (short : ¬G.HasCycleAtLeast 11) (scarce : (light mark).card≤3) :
    G.edgeCount≤3*(n-1) := by
  apply C13CliqueEightShortBudget.cap_of_short_cycles G
  rintro ⟨k,lo,w,once,edges⟩
  have hi : k≤10 := by by_contra! h;exact short ⟨k,by omega,w,once,edges⟩
  obtain ⟨R,labels⟩ := cycle_rim G w once edges
  let markOn (i : Fin k) := mark (w i)
  let no := light markOn
  have counts := light_count markOn
  have used : no.map ⟨w,once⟩⊆light mark := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have card := Finset.card_le_card used
  rw [Finset.card_map] at card
  change no.card+_ = k at counts
  obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq
    (show 4≤((Finset.univ : Finset (Fin k)).filter markOn).card by omega)
  let e := (finCongr size.symm).trans T.equivFin.symm
  let t : Fin 4 ↪ Fin k := ⟨fun i=>(e i).val,fun _ _ eq=>e.injective (Subtype.ext eq)⟩
  have ok (i : Fin 4) : mark (R.vertices (t i)) := by
    rw [labels]
    exact (Finset.mem_filter.mp (sub (e i).property)).2
  have p : Free (C12ShortCircumference.relation (C13ColourBlockFrontier.booleanView G)) mark := by
    simpa only [C13ColourBlockFrontier.relation_view] using free
  exact four_forbidden _ p R lo hi t ok

private theorem local_bound {n : Nat} (G : Graph n) (mark : Fin n→Prop)
    (free : Free G mark) (short : ¬G.HasCycleAtLeast 11) (two : G.IsTwoConnected) :
    G.edgeCount≤4*(n-1)+2*((light mark).card-1) := by
  by_cases has : G.HasCycleAtLeast 9
  · obtain ⟨k,lo,w,once,edges⟩ := has
    have hi : k≤10 := by by_contra! h;exact short ⟨k,by omega,w,once,edges⟩
    have span : k≤n := by
      have h := Fintype.card_le_of_injective w once
      simpa only [Fintype.card_fin] using h
    obtain ⟨R,_⟩ := cycle_rim G w once edges
    let F := C13ColourBlockFrontier.booleanView G
    have graphEq : C12ShortCircumference.relation F=G := C13ColourBlockFrontier.relation_view G
    have src : Free (C12ShortCircumference.relation F) mark := graphEq.symm ▸ free
    have conn : (C12ShortCircumference.relation F).IsTwoConnected := graphEq.symm ▸ two
    have marked := at_most_two F R lo hi conn mark src
    have counts := light_count mark
    have edge : G.edgeCount≤5*(n-1) := by
      by_cases small : n<11
      · have cert : ∀ j : Fin 11,(edgePairs j.val).length≤5*(j.val-1) := by decide +kernel
        exact List.countP_le_length.trans (cert ⟨n,small⟩)
      have cap := KopylovOdd.kopylov_odd (m:=5) G (by decide) (by omega) two short
      have five : Nat.choose 5 2=10 := by decide
      have nine : Nat.choose 9 2=36 := by decide
      norm_num [five,nine] at cap
      omega
    omega
  have edges := C13CliqueSevenCircumference.at_nine G has
  omega

private theorem pull_light {n s : Nat} (mark : Fin n→Prop) (f : Fin s ↪ Fin n)
    (side : Fin n→Prop) (within : ∀ i, side (f i)) (onto : ∀ x,side x→∃ i,f i=x) :
    (light (fun i=>mark (f i))).map f=(light mark).filter side := by
  ext x
  simp only [light,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨hi,within i⟩
  rintro ⟨hx,whereX⟩
  obtain ⟨i,rfl⟩ := onto x whereX
  exact ⟨i,hx,rfl⟩

theorem paid {n : Nat} (G : Graph n) (mark : Fin n→Prop)
    (free : Free G mark) (short : ¬G.HasCycleAtLeast 11) :
    G.edgeCount≤4*(n-1)+2*((light mark).card-1) := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases empty : G.edgeCount=0
    · omega
    have room : 2≤n := by
      apply Nat.le_of_not_lt
      exact fun h=>empty ((short6Block% RamseyC9.Graph.edge_count_zero_of_order_lt_two) G h)
    by_cases size : n=2
    · have small : (edgePairs n).length≤1 := by rw [size];decide +kernel
      have le : G.edgeCount≤(edgePairs n).length := List.countP_le_length
      omega
    by_cases two : G.IsTwoConnected
    · exact local_bound G mark free short two
    obtain ⟨S⟩ := (short6Block% RamseyC9.Graph.exists_vertex_split) G (by omega) two
    let left := (short6Block% RamseyC9.Graph.VertexSplit.left) S
    let right := (short6Block% RamseyC9.Graph.VertexSplit.right) S
    let A := (short6Block% RamseyC9.VertexSubset.select) left
    let B := (short6Block% RamseyC9.VertexSubset.select) right
    obtain ⟨_,_,someRight⟩ := ((short6Block% RamseyC9.Graph.VertexSplit.right_only) S)
    obtain ⟨_,_,someLeft⟩ := ((short6Block% RamseyC9.Graph.VertexSplit.left_only) S)
    have aSmall : A.order<n := (short6Block% RamseyC9.VertexSubset.select_order_lt) left someRight
    have bSmall : B.order<n := (short6Block% RamseyC9.VertexSubset.select_order_lt) right someLeft
    have aPos : 0<A.order := (short6Block% RamseyC9.VertexSubset.select_order_pos) left
      ((short6Block% RamseyC9.Graph.VertexSplit.left_joint) S)
    have bPos : 0<B.order := (short6Block% RamseyC9.VertexSubset.select_order_pos) right
      ((short6Block% RamseyC9.Graph.VertexSplit.right_joint) S)
    have recuse (D : VertexSubset n) (smaller : D.order<n) :
        (G.induced D.vertex).edgeCount≤4*(D.order-1)+2*((light (mark∘D.vertex)).card-1) := by
      apply ih D.order smaller (G.induced D.vertex) (mark∘D.vertex)
      · rintro k large x y hx hy ⟨P⟩
        exact free k large (D.vertex x) (D.vertex y) hx hy ⟨⟨D.vertex∘P.vertex,
          D.injective.comp P.injective,congrArg D.vertex P.first,congrArg D.vertex P.last,P.consecutive⟩⟩
      rintro ⟨k,long,w,once,edges⟩
      exact short ⟨k,long,D.vertex∘w,D.injective.comp once,edges⟩
    have l := recuse A aSmall
    have r := recuse B bSmall
    have ml := pull_light mark ⟨A.vertex,A.injective⟩ left
      ((short6Block% RamseyC9.VertexSubset.select_mem) left)
      (fun _ hx=>(short6Block% RamseyC9.VertexSubset.select_surj) left hx)
    have mr := pull_light mark ⟨B.vertex,B.injective⟩ right
      ((short6Block% RamseyC9.VertexSubset.select_mem) right)
      (fun _ hx=>(short6Block% RamseyC9.VertexSubset.select_surj) right hx)
    have lSize := congrArg Finset.card ml
    have rSize := congrArg Finset.card mr
    rw [Finset.card_map] at lSize rSize
    change (light (mark∘A.vertex)).card=_ at lSize
    change (light (mark∘B.vertex)).card=_ at rSize
    rw [lSize] at l
    rw [rSize] at r
    let L := (light mark).filter left
    let R := (light mark).filter right
    have lRoom : L.card≤(light mark).card := Finset.card_le_card (Finset.filter_subset _ _)
    have rRoom : R.card≤(light mark).card := Finset.card_le_card (Finset.filter_subset _ _)
    have all : L∪R⊆light mark := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have intersect : (L∩R).card≤1 := by
      have sub : L∩R⊆{(short6Block% RamseyC9.Graph.VertexSplit.joint) S} := by
        intro x hx
        obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_singleton.mpr (((short6Block% RamseyC9.Graph.VertexSplit.overlap) S) x
          (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hr).2)
      exact (Finset.card_le_card sub).trans (by simp)
    have counts := Finset.card_union_add_card_inter L R
    have capUnion := Finset.card_le_card all
    have pay : (L.card-1)+(R.card-1)≤(light mark).card-1 := by omega
    have sizeSum := (short6Block% RamseyC9.Graph.VertexSplit.side_orders) S
    change A.order+B.order=n+1 at sizeSum
    have edges := (short6Block% RamseyC9.Graph.VertexSplit.edge_count) S
    change G.edgeCount=(G.induced A.vertex).edgeCount+(G.induced B.vertex).edgeCount at edges
    change _≤4*(A.order-1)+2*(L.card-1) at l
    change _≤4*(B.order-1)+2*(R.card-1) at r
    omega

#print axioms few
#print axioms paid
end Erdos556External.C13CliqueSixWeightedBlocks
