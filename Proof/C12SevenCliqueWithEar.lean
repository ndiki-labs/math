module
import all C12LargeCliqueExclusion

/-! Christian Hissibini, private. In the seven-clique case the
reserved ear has exactly three internal vertices. Its longer arm
handles the first geodesic center. -/
namespace Erdos556External.C12SevenCliqueWithEar

open RamseyC12 C12ExteriorGeodesic C12ExteriorEar C12CliqueEar C12ReservedEarArm
open SimpleGraph
set_option autoImplicit false

private theorem center_contact {n : Nat} {G : Graph n} {f : Fin 7→Fin n}
    (once : Function.Injective f) (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (avoid : ¬ContainsC12 G) {I : Set (Fin n)} {reserved : Set (Fin 7)}
    (B : Ear G f 3 (by decide)) (hidden : ∀ j,B.interior j∈I) (clean : ∀ a,f a∉I)
    (first : B.start∈reserved) (last : B.finish∈reserved)
    (C : Conn G f I reserved) (long : 10≤C.walk.length)
    (i : Nat) (center : i=2 ∨ i=5 ∨ i=8)
    (j : Fin 3) (edge : G.adj (C.walk.getVert i).val (B.interior j)=true) :
    i=8 ∧ j=1 := by
  let fullArm : Arm G f I reserved 3 (by decide) :=
    ⟨B.interior,B.distinct,hidden,B.finish,last,B.steps,B.leaves⟩
  let reverse (t : Fin 3) : Fin 3 := ⟨2-t.val,by omega⟩
  let backArm : Arm G f I reserved 3 (by decide) :=
    { path := B.interior ∘ reverse
      distinct := B.distinct.comp (fun x y eq=>Fin.ext (by
        have same := congrArg Fin.val eq
        change 2-x.val=2-y.val at same
        have hx:=x.isLt
        have hy:=y.isLt
        omega))
      interior := fun t=>hidden (reverse t)
      target := B.start
      targetReserved := first
      edges := by
        intro a b step
        change G.adj (B.interior (reverse a)) (B.interior (reverse b))=true
        rw [G.symm]
        apply B.steps
        change 2-a.val=2-b.val+1
        have hb:=b.isLt
        omega
      leave := (G.symm _ _).trans B.enters }
  let leftOne : Arm G f I reserved 1 (by decide) :=
    { path := fun _=>B.interior 0
      distinct := fun x y _=>Subsingleton.elim x y
      interior := fun _=>hidden 0
      target := B.start
      targetReserved := first
      edges := fun a b h=>False.elim (by have ha:=a.isLt;have hb:=b.isLt;omega)
      leave := (G.symm _ _).trans B.enters }
  let rightOne : Arm G f I reserved 1 (by decide) :=
    { path := fun _=>B.interior 2
      distinct := fun x y _=>Subsingleton.elim x y
      interior := fun _=>hidden 2
      target := B.finish
      targetReserved := last
      edges := fun a b h=>False.elim (by have ha:=a.isLt;have hb:=b.isLt;omega)
      leave := B.leaves }
  let central : Fin 2→Fin 3 := Fin.castLE (by decide : 2≤3) ∘ Fin.rev
  let midArm : Arm G f I reserved 2 (by decide) :=
    { path := B.interior ∘ central
      distinct := B.distinct.comp ((Fin.castLE_injective _).comp Fin.rev_injective)
      interior := fun t=>hidden (central t)
      target := B.start
      targetReserved := first
      edges := by
        intro a b step
        have ha : a=0 := Fin.ext (by have hb:=b.isLt;omega)
        have hb : b=1 := Fin.ext (by have hb:=b.isLt;omega)
        subst a
        subst b
        exact (G.symm _ _).trans (B.steps 0 1 rfl)
      leave := (G.symm _ _).trans B.enters }
  rcases center with rfl | rfl | rfl
  · have form : j=0 ∨ j=1 ∨ j=2 := by
      have h:=j.isLt
      have shape : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
      exact shape.imp (fun e=>Fin.ext e) (fun e=>e.imp (fun h=>Fin.ext h) (fun h=>Fin.ext h))
    rcases form with rfl | rfl | rfl
    · exact False.elim (no_early_arm once clique avoid C 2 (by omega) (by decide) fullArm clean (by decide) (by decide) edge)
    · exact False.elim (no_early_arm once clique avoid C 2 (by omega) (by decide) midArm clean (by decide) (by decide) edge)
    · exact False.elim (no_early_arm once clique avoid C 2 (by omega) (by decide) backArm clean (by decide) (by decide) edge)
  · have form : j=0 ∨ j=1 ∨ j=2 := by
      have h:=j.isLt
      have shape : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
      exact shape.imp (fun e=>Fin.ext e) (fun e=>e.imp (fun h=>Fin.ext h) (fun h=>Fin.ext h))
    rcases form with rfl | rfl | rfl
    · exact False.elim (no_early_arm once clique avoid C 5 (by omega) (by decide) leftOne clean (by decide) (by decide) edge)
    · exact False.elim (no_early_arm once clique avoid C 5 (by omega) (by decide) midArm clean (by decide) (by decide) edge)
    · exact False.elim (no_early_arm once clique avoid C 5 (by omega) (by decide) rightOne clean (by decide) (by decide) edge)
  have no0 : j≠0 := by
    rintro rfl
    exact no_early_arm once clique avoid C 8 (by omega) (by decide) leftOne clean (by decide) (by decide) edge
  have no2 : j≠2 := by
    rintro rfl
    exact no_early_arm once clique avoid C 8 (by omega) (by decide) rightOne clean (by decide) (by decide) edge
  refine ⟨rfl,Fin.ext ?_⟩
  have h0 : j.val≠0 := fun eq=>no0 (Fin.ext eq)
  have h2 : j.val≠2 := fun eq=>no2 (Fin.ext eq)
  have jTop := j.isLt
  omega

private theorem connection_length {n : Nat} {G : Graph n} {f : Fin 7→Fin n}
    (once : Function.Injective f) (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (avoid : ¬ContainsC12 G) (B : Ear G f 3 (by decide))
    {I : Set (Fin n)} {reserved : Set (Fin 7)}
    (hidden : ∀ j,B.interior j∈I) (first : B.start∈reserved) (last : B.finish∈reserved)
    (C : Conn G f I reserved) : 10≤C.walk.length := by
  by_contra! brief
  obtain ⟨E,available,fresh⟩ := ear_of_connection C (fun j=>Or.inr ⟨j,rfl⟩)
  have positive : 1≤C.walk.length := by
    by_contra! zero
    have eq : C.walk.getVert 0=C.walk.getVert C.walk.length :=
      congrArg C.walk.getVert (by omega)
    exact C.pair.1 (C.walk.getVert_zero.symm.trans (eq.trans C.walk.getVert_length))
  by_cases below : C.walk.length+2≤5
  · apply avoid
    exact C12TwoCliqueEars.cycle_of_distinct_end_pairs G f once clique _ _ E B
      (fun a b eq=>fresh a (Or.inl (eq.symm ▸ hidden b))) (by
        rintro (⟨eq,_⟩ | ⟨eq,_⟩)
        · exact available (eq.symm ▸ first)
        exact available (eq.symm ▸ last)) (by omega) (by omega)
  exact no_long_ear G f once clique avoid _ E (by omega) (by omega)

private theorem numeric_bound :
    ∀ n : Fin 46,36≤n.val → n.val-7<3*(step n.val+2)-1+connectivityFloor n.val := by decide +kernel

theorem excludes_with_four_ear (n : Fin 46) (large : 36≤n.val) (G : Graph n.val)
    (minimal : MinimalAbove ceiling G) (avoid : ¬ContainsC12 G)
    (f : Fin 7→Fin n.val) (once : Function.Injective f)
    (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (B : Ear G f 3 (by decide)) : False := by
  classical
  let I := Set.range B.interior
  let reserved : Set (Fin 7) := {B.start,B.finish}
  have size : I.ncard=3 := by
    rw [show I=Set.range B.interior by rfl,Set.ncard_range_of_injective B.distinct,
      Nat.card_eq_fintype_card,Fintype.card_fin]
  have reserveSize : reserved.ncard=2 := Set.ncard_pair B.different
  have room : ∃ a,a∉reserved := by
    by_contra! all
    rw [Set.eq_univ_of_forall all,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at reserveSize
    omega
  have clean (a : Fin 7) : f a∉I := by
    rintro ⟨j,eq⟩
    exact B.outside j a eq
  have first : B.start∈reserved := by simp [reserved]
  have last : B.finish∈reserved := by simp [reserved]
  have reserveEdge (_ : (I∪f '' reserved).ncard=5) :
      ∃ x∈I∪f '' reserved,∃ y∈I∪f '' reserved,G.adj x y=true :=
    ⟨f B.start,Or.inr ⟨_,first,rfl⟩,f B.finish,Or.inr ⟨_,last,rfl⟩,clique _ _ B.different⟩
  have exterior := C12DenseCliqueAttachment.exterior_edge G minimal large (by omega) (by decide)
    f once clique avoid I (by omega) (by omega)
  obtain ⟨C⟩ := C12MinimalExterior.minimum_connection_from_edge G minimal large (by omega)
    (by decide) f once I reserved (by omega) (by omega) clean room reserveEdge exterior
  have hidden (j : Fin 3) : B.interior j∈I := ⟨j,rfl⟩
  have long := connection_length once clique avoid B hidden first last C
  have early (j : Fin 3) (no : j≠2) (x : Fin n.val) (hx : x∈I) :
      ¬(physicalGraph G).Adj (C.walk.getVert (2+3*j.val)).val x := by
    rintro edge
    obtain ⟨u,rfl⟩ := hx
    have bound := j.isLt
    have center : 2+3*j.val=2 ∨ 2+3*j.val=5 ∨ 2+3*j.val=8 := by omega
    have h := center_contact once clique avoid B hidden clean first last C long _ center u edge
    exact no (Fin.ext (by omega))
  have late (x : Fin n.val) (hx : x∈I) (y : Fin n.val) (hy : y∈I)
      (left : (physicalGraph G).Adj (C.walk.getVert 8).val x)
      (right : (physicalGraph G).Adj (C.walk.getVert 8).val y) : x=y := by
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    have one := center_contact once clique avoid B hidden clean first last C long 8 (Or.inr (Or.inr rfl)) u left
    have two := center_contact once clique avoid B hidden clean first last C long 8 (Or.inr (Or.inr rfl)) v right
    exact congrArg B.interior (one.2.trans two.2.symm)
  have impossible := C12ExteriorCounting.count G minimal large (by omega) (by decide)
    f once (C12DenseCliqueAttachment.min_degree G minimal large) I clean reserved C long early late
  exact (Nat.not_le_of_gt (numeric_bound n large)) impossible

set_option pp.fullNames true in
#check @excludes_with_four_ear
#print axioms excludes_with_four_ear

end Erdos556External.C12SevenCliqueWithEar
