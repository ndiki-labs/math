module
import all Erdos556External.ActualInitialBipartition
import all Erdos556External.PrescribedBipartitePaths

/-! Private necessary supplier, Christian Hissibini. r85 initial ramp/core:
the lists are the two actual Boolean fibres of the recruited core. Every
native prescribed path is transported to the original colouring, including
its full support. No arbitrary witness view replaces the induced graph. -/
namespace Erdos556External.ActualInitialPaths
open Erdos556 Erdos556.OddWindows
open ActualCoreComponents BipartiteLayerTransport
open scoped Classical
set_option autoImplicit false

noncomputable def sides {N:Nat} (xs:List (Fin N))
    (part:{v:Fin N // v∈xs} → Bool) (i:Bool):List (Fin N):=
  (xs.attach.filter (fun v=>decide (part v=i))).map Subtype.val

theorem mem_sides {N:Nat} (xs:List (Fin N))
    (part:{v:Fin N // v∈xs} → Bool) (i:Bool) (x:Fin N):
    x∈sides xs part i ↔ ∃hx:x∈xs,part ⟨x,hx⟩=i := by
  classical
  constructor
  · intro member
    obtain ⟨v,inside,rfl⟩:=List.mem_map.mp member
    exact ⟨v.property,of_decide_eq_true (List.mem_filter.mp inside).2⟩
  · rintro ⟨hx,label⟩
    exact List.mem_map.mpr ⟨⟨x,hx⟩,
      List.mem_filter.mpr ⟨List.mem_attach xs _,by simpa using label⟩,rfl⟩

theorem sides_distinct {N:Nat} (xs:List (Fin N)) (distinct:xs.Nodup)
    (part:{v:Fin N // v∈xs} → Bool) (i:Bool):(sides xs part i).Nodup := by
  classical
  exact ((distinct.attach).filter _).map Subtype.val_injective

theorem sides_apart {N:Nat} (xs:List (Fin N))
    (part:{v:Fin N // v∈xs} → Bool) (i:Bool)
    (x:Fin N) (hx:x∈sides xs part i) (y:Fin N) (hy:y∈sides xs part (!i)):x≠y := by
  obtain ⟨hx,labelX⟩:=(mem_sides xs part i x).mp hx
  obtain ⟨hy,labelY⟩:=(mem_sides xs part (!i) y).mp hy
  intro same
  subst y
  have labels:i=(!i):=labelX.symm.trans labelY
  cases i <;> cases labels

theorem sides_cover {N:Nat} (xs:List (Fin N))
    (part:{v:Fin N // v∈xs} → Bool) (x:{v:Fin N // v∈xs}):
    x.val∈pool (sides xs part) := by
  have inside:x.val∈sides xs part (part x):=(mem_sides xs part (part x) x.val).mpr ⟨x.property,rfl⟩
  unfold pool
  cases h:part x
  · exact List.mem_append_left _ (h ▸ inside)
  · exact List.mem_append_right _ (h ▸ inside)

theorem sides_length {N:Nat} (xs:List (Fin N))
    (part:{v:Fin N // v∈xs} → Bool):(pool (sides xs part)).length=xs.length := by
  classical
  have opposite:(fun v=>decide (part v=true))=(fun v=>!decide (part v=false)) := by
    funext v
    cases part v <;> rfl
  have count:=List.length_eq_length_filter_add (l:=xs.attach) (fun v=>decide (part v=false))
  simpa only [pool,sides,List.length_append,List.length_map,opposite,List.length_attach] using count.symm

theorem recruit {m:Nat} (tail:1499 ≤ m)
    (colour:EdgeColouring (8*m+1)) (symmetric:∀x y,colour x y=colour y x)
    (cycleFree:¬MonochromaticCycle (2*m+1) colour):
    ∃blue:Fin 3,CoreBudgetTail.dominantFloor m ≤
      (RamseyC9.colourGraph colour symmetric blue).edgeCount ∧
    ∃initial:Bool → List (Fin (8*m+1)),
      ExactPaths (fun x y=>colour x y=blue) initial 6 (2*m-1) ∧
      (∀i,(initial i).Nodup) ∧
      (∀i,∀x∈initial i,∀y∈initial (!i),x≠y) ∧
      (∀i,∀x∈initial i,∀y∈initial i,x≠y → colour x y≠blue) ∧
      4*m+1 ≤ (pool initial).length := by
  classical
  obtain ⟨blue,density,H,part,proper⟩:=ActualInitialBipartition.recruit tail colour symmetric cycleFree
  have cutFree:=InitialCoreCutExclusion.no_bounded_separator tail colour symmetric cycleFree blue H
  have connected:=InitialCoreConnectivity.actual_core_connected tail colour symmetric blue H cutFree
  let initial:=sides H.vertices part
  refine ⟨blue,density,initial,?_,sides_distinct H.vertices H.distinct part,
    sides_apart H.vertices part,?_,?_⟩
  · let δ:=(H.vertices.length+3)/4+250
    have minimum:∀x,δ ≤ TwoPathExtension.degree (coreGraph H).Adj x := by
      intro x
      have same:TwoPathExtension.degree (coreGraph H).Adj x=
          TwoPathExtension.degree
            ((InitialCoreConnectivity.actualGraph (RamseyC9.colourGraph colour symmetric blue)).induce
              {v|v∈H.vertices}).Adj x:=Fintype.card_congr (Equiv.refl _)
      rw [same,family_degree _ H.vertices H.distinct x]
      exact H.minimum x.val x.property
    have order:=family_order H.vertices H.distinct
    have dense:Fintype.card {v:Fin (8*m+1) // v∈H.vertices}+1000 ≤ 4*δ := by
      rw [order]
      dsimp only [δ]
      omega
    intro i j x memberX y memberY different target lower upper parity
    obtain ⟨hx,labelX⟩:=(mem_sides H.vertices part i x).mp memberX
    obtain ⟨hy,labelY⟩:=(mem_sides H.vertices part j y).mp memberY
    let xH:{v:Fin (8*m+1) // v∈H.vertices}:=⟨x,hx⟩
    let yH:{v:Fin (8*m+1) // v∈H.vertices}:=⟨y,hy⟩
    have room:target < Fintype.card {v:Fin (8*m+1) // v∈H.vertices} := by
      rw [order]
      have enough:=H.lower
      omega
    have degreeRoom:target+3 < 2*δ := by
      have enough:=H.lower
      dsimp only [δ]
      omega
    have actualParity:BipartiteLayerTransport.parity (part xH) (part yH) target := by
      simpa only [xH,yH,labelX,labelY] using parity
    obtain ⟨P,first,last⟩:=PrescribedBipartitePaths.exact_path (coreGraph H) minimum dense
      connected part proper room degreeRoom lower xH yH
      (by intro same;exact different (congrArg Subtype.val same)) actualParity
    refine ⟨{
      path:={
        vertex:=fun k=>(P.vertex k).val
        injective:=by intro s t same;exact P.injective (Subtype.ext same)
        step:=by intro k;exact (P.step k).2 }
      starts:=congrArg Subtype.val first
      ends:=congrArg Subtype.val last
      inside:=fun k=>sides_cover H.vertices part (P.vertex k) }⟩
  · intro i x memberX y memberY different blueEdge
    obtain ⟨hx,labelX⟩:=(mem_sides H.vertices part i x).mp memberX
    obtain ⟨hy,labelY⟩:=(mem_sides H.vertices part i y).mp memberY
    have edge:(coreGraph H).Adj ⟨x,hx⟩ ⟨y,hy⟩:=⟨different,blueEdge⟩
    exact proper _ _ edge (labelX.trans labelY.symm)
  · change 4*m+1 ≤ (pool (sides H.vertices part)).length
    rw [sides_length]
    exact H.lower

#check recruit
#print axioms recruit
end Erdos556External.ActualInitialPaths
