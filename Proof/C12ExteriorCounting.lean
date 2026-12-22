module
import all C12ExteriorGeodesic
import all C12MinimalConnectivity

/-! Christian Hissibini, private. Count three disjoint closed exterior
neighborhoods and the vertices attached to the clique, in the actual
deleted graph. The degree loss to the reserved interior is paid once. -/
namespace Erdos556External.C12ExteriorCounting

open RamseyC12 C12ExteriorGeodesic SimpleGraph
set_option autoImplicit false

private theorem stays {V : Type} {G : SimpleGraph V} {x y : V} (p : G.Walk x y)
    {good : V→Prop} (closed : ∀ a b,good a → G.Adj a b → good b) (start : good x) : good y := by
  induction p with
  | nil => exact start
  | cons edge rest ih => exact ih (closed _ _ start edge)

theorem count {n r δ : Nat} (G : Graph n) (minimal : MinimalAbove ceiling G)
    (lower : 36≤n) (upper : n≤45) (nonemptyClique : 1≤r)
    (f : Fin r→Fin n) (once : Function.Injective f)
    (minimum : ∀ x,δ≤((physicalGraph G).neighborSet x).ncard) (I : Set (Fin n))
    (clean : ∀ a,f a∉I) (reserved : Set (Fin r))
    (C : MinimumConnection ((physicalGraph G).induce (I∪Set.range f)ᶜ)
      (fun u j=>G.adj u.val (f j)=true) (·∉reserved))
    (long : 10≤C.walk.length)
    (noLoss : ∀ j : Fin 3,j≠2 → ∀ z∈I,
      ¬(physicalGraph G).Adj (C.walk.getVert (2+3*j.val)).val z)
    (lastLoss : ∀ x∈I,∀ y∈I,
      (physicalGraph G).Adj (C.walk.getVert 8).val x →
      (physicalGraph G).Adj (C.walk.getVert 8).val y → x=y) :
    3*(δ+1)-1+connectivityFloor n≤n-r := by
  classical
  let H := physicalGraph G
  let Q := Set.range f
  let T := (I∪Q)ᶜ
  let F := H.induce T
  let center (j : Fin 3) : T := C.walk.getVert (2+3*j.val)
  let around (j : Fin 3) : Finset T := insert (center j) (F.neighborFinset (center j))
  let att : Finset T := Finset.univ.filter (fun v=>∃ j,H.Adj v.val (f j))
  have notAttached (j : Fin 3) (a : Fin r) : ¬H.Adj (center j).val (f a) := by
    have jBound := j.isLt
    exact interior_unattached C (2+3*j.val) (by omega) (by omega) a
  have rowAvoid (j : Fin 3) : Disjoint (around j) att := by
    apply Finset.disjoint_left.mpr
    intro v near member
    obtain ⟨a,hit⟩ := (Finset.mem_filter.mp member).2
    rcases Finset.mem_insert.mp near with equal | neighbor
    · exact notAttached j a (equal ▸ hit)
    have joined : F.Adj (center j) v := (SimpleGraph.mem_neighborFinset _ _ _).mp neighbor
    have jBound := j.isLt
    exact no_neighbor_attachment C (2+3*j.val) (by omega) (by omega) v joined a hit
  have separated {i j : Fin 3} (ordered : i.val<j.val) : Disjoint (around i) (around j) := by
    apply Finset.disjoint_left.mpr
    intro z left right
    have jBound := j.isLt
    have l := (Finset.mem_insert.mp left).imp id ((SimpleGraph.mem_neighborFinset _ _ _).mp)
    have r := (Finset.mem_insert.mp right).imp id ((SimpleGraph.mem_neighborFinset _ _ _).mp)
    exact disjoint_closed_neighborhoods C (2+3*i.val) (2+3*j.val)
      (by omega) (by omega) z l r
  let lost (j : Fin 3) : Finset (Fin n) :=
    Finset.univ.filter (fun z=>z∈I ∧ H.Adj (center j).val z)
  let embed : T ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  have lossCount (j : Fin 3) : δ+1≤(around j).card+(lost j).card := by
    let outside := (F.neighborFinset (center j)).map embed
    have cover : H.neighborFinset (center j).val ⊆ outside∪lost j := by
      intro z hz
      have edge := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
      by_cases insideI : z∈I
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,insideI,edge⟩)
      have outsideQ : z∉Q := by
        rintro ⟨a,rfl⟩
        exact notAttached j a edge
      let v : T := ⟨z,fun member=>member.elim insideI outsideQ⟩
      have interior : F.Adj (center j) v := edge
      have near := (SimpleGraph.mem_neighborFinset _ _ _).mpr interior
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v,near,rfl⟩)
    have bound := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    rw [SimpleGraph.card_neighborFinset_eq_degree,Finset.card_map] at bound
    have noLoop : center j∉F.neighborFinset (center j) :=
      fun member=>F.irrefl ((SimpleGraph.mem_neighborFinset _ _ _).mp member)
    have aroundCard : (around j).card=(F.neighborFinset (center j)).card+1 :=
      Finset.card_insert_of_notMem noLoop
    have d : δ≤H.degree (center j).val := by
      rw [←SimpleGraph.card_neighborFinset_eq_degree,←Set.ncard_coe_finset,SimpleGraph.coe_neighborFinset]
      exact minimum _
    omega
  have zeroLoss (j : Fin 3) (early : j≠2) : (lost j).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨inside,edge⟩ := (Finset.mem_filter.mp hx).2
    exact noLoss j early x inside edge
  have oneLoss : (lost 2).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨insideX,edgeX⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨insideY,edgeY⟩ := (Finset.mem_filter.mp hy).2
    exact lastLoss x insideX y insideY edgeX edgeY
  let U := (around 0∪around 1)∪around 2
  have outsideCount : 3*(δ+1)-1≤U.card := by
    have d0 := lossCount 0
    have d1 := lossCount 1
    have d2 := lossCount 2
    rw [zeroLoss 0 (by decide),Nat.add_zero] at d0
    rw [zeroLoss 1 (by decide),Nat.add_zero] at d1
    have d01 := separated (i := 0) (j := 1) (by decide)
    have d02 := separated (i := 0) (j := 2) (by decide)
    have d12 := separated (i := 1) (j := 2) (by decide)
    rw [show U=(around 0∪around 1)∪around 2 by rfl,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d02,d12⟩),
        Finset.card_union_of_disjoint d01]
    omega
  have disjointU : Disjoint U att :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨rowAvoid 0,rowAvoid 1⟩,rowAvoid 2⟩
  have packed : U.card+att.card≤Fintype.card T := by
    rw [←Finset.card_union_of_disjoint disjointU]
    exact Finset.card_le_univ _
  let drop : Set (Fin n) := I∪(embed '' (att : Set T))
  have dropSize : drop.ncard≤I.ncard+att.card := by
    have union := Set.ncard_union_le I (embed '' (att:Set T))
    have image : (embed '' (att:Set T)).ncard≤(att:Set T).ncard := Set.ncard_image_le
    rw [Set.ncard_coe_finset] at image
    exact union.trans (Nat.add_le_add_left image _)
  have floorPaid : connectivityFloor n≤drop.ncard := by
    by_contra! few
    have connected := C12MinimalConnectivity.below_floor G minimal lower upper drop few
    let a : Fin r := ⟨0,by omega⟩
    let q : ↥(dropᶜ) := ⟨f a,by
      rintro (inside | ⟨v,_,eq⟩)
      · exact clean a inside
      exact v.property (Or.inr ⟨a,eq.symm⟩)⟩
    let x := center 0
    have xNotAtt : x∉att := by
      intro h
      have member : x∈around 0 := Finset.mem_insert_self _ _
      exact (Finset.disjoint_left.mp (rowAvoid 0)) member h
    let u : ↥(dropᶜ) := ⟨x.val,by
      rintro (inside | ⟨v,hv,eq⟩)
      · exact x.property (Or.inl inside)
      exact xNotAtt (Subtype.ext eq ▸ hv)⟩
    obtain ⟨p⟩ := connected q u
    have uInQ : u.val∈Q := stays p (good := fun z=>z.val∈Q) (by
      intro a b atQ edge
      by_contra outside
      obtain ⟨j,eq⟩ := atQ
      have offI : b.val∉I := fun yes=>b.property (Or.inl yes)
      let bT : T := ⟨b.val,fun any=>any.elim offI outside⟩
      have inAtt : bT∈att := Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,by rw [eq];exact edge.symm⟩
      exact b.property (Or.inr ⟨bT,inAtt,rfl⟩)) ⟨a,rfl⟩
    exact x.property (Or.inr uInQ)
  have orderQ : Q.ncard=r := by
    rw [Set.ncard_range_of_injective once,Nat.card_eq_fintype_card,Fintype.card_fin]
  have disjointIQ : Disjoint I Q := Set.disjoint_left.mpr (by
    intro z inI inQ
    obtain ⟨a,rfl⟩ := inQ
    exact clean a inI)
  have full : (I∪Q).ncard=I.ncard+r := by
    rw [Set.ncard_union_eq disjointIQ,orderQ]
  have complement : (I∪Q).ncard+Fintype.card T=n := by
    have sum := Set.ncard_add_ncard_compl (I∪Q)
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at sum
    change (I∪Q).ncard+Nat.card T=n at sum
    rwa [Nat.card_eq_fintype_card] at sum
  omega

#print axioms count

end Erdos556External.C12ExteriorCounting
