module
public meta import Lean.PrivateName
import all Odd35SixDetourMixedProfile
import all Odd35SixDetourMixedOrders

namespace Erdos556External.Odd35SixDetourMixed
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd36SixDetourMixedRoutes (rows)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

macro "odd35OldMixedSix%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39SixDetour name.getId))

macro "odd35OldMixedFamily%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension
    `Erdos556External.TwoPathExtension.family_budget))

theorem exclude_left {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+13≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b.val≠c.val)
    (evenB : ∀ j : Fin 7,j.val%2=0→G.Adj (Q.vertex j) b.val.val)
    (c0 : G.Adj (Q.vertex 0) c.val.val) (c2 : G.Adj (Q.vertex 2) c.val.val)
    (cCap : contacts Q c.val.val≤3)
    (heavy : 14<contacts Q b.val.val+contacts Q c.val.val+
      contacts Q (Q.vertex 1)+contacts Q (Q.vertex 2)) : False := by
  classical
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let B := rows T b.val c.val
  let row (r : Fin 4) (z : Z) := G.Adj (B r).val z.val.val
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  have bFresh (j : Fin 7) : T.vertex j≠b.val := b.property j
  have cFresh (j : Fin 7) : T.vertex j≠c.val := c.property j
  have tDistinct (i j : Fin 7) (ne : i≠j) : T.vertex i≠T.vertex j :=
    fun same=>ne (T.injective same)
  have noEdge : ¬G.Adj b.val.val c.val.val := by
    intro edge
    let order : List (Outside P) :=
      [T.vertex 0,c.val,b.val,T.vertex 2,T.vertex 3,T.vertex 4,T.vertex 5,T.vertex 6]
    have nod : order.Nodup := by
      simp [order,List.nodup_cons,tDistinct,bFresh,cFresh,fun k=>(bFresh k).symm,
        fun k=>(cFresh k).symm,Ne.symm different]
    have walk : Erdos556Splices.Chain (outsideEdge P) order :=
      .cons c0 (.cons edge.symm (.cons (evenB 2 rfl).symm (.cons (Q.step 2)
        (.cons (Q.step 3) (.cons (Q.step 4) (.cons (Q.step 5) (.single _)))))))
    let R := Erdos556.IndexedPaths.ofList order ⟨nod,walk⟩ (by rfl : order.length=8)
    exact detour ⟨1,by decide,by decide,forgetOutside P R,rfl,rfl,
      fun i j=>(R.vertex j).property i⟩
  have notOneOrThree (w : Z) (e0 : G.Adj (Q.vertex 0) w.val.val)
      (e2 : G.Adj (Q.vertex 2) w.val.val) :
      ¬G.Adj (Q.vertex 1) w.val.val ∧ ¬G.Adj (Q.vertex 3) w.val.val := by
    constructor
    · intro hit
      exact noLift (CommonNeighborExtension.consecutive (edge:=outsideEdge P)
        (fun _ _ e=>e.symm) T w.val w.property 0 1 rfl e0.symm hit.symm)
    intro hit
    exact noLift (CommonNeighborExtension.consecutive (edge:=outsideEdge P)
      (fun _ _ e=>e.symm) T w.val w.property 2 3 rfl e2.symm hit.symm)
  have omitB (i : Fin 4) : ¬row i b := by
    have notOdd := notOneOrThree b (evenB 0 rfl) (evenB 2 rfl)
    have options : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases options with rfl|rfl|rfl|rfl
    · exact notOdd.1
    · exact notOdd.2
    · exact fun hit=>G.irrefl hit
    exact fun hit=>noEdge hit.symm
  have omitC (i : Fin 4) : ¬row i c := by
    have notOdd := notOneOrThree c c0 c2
    have options : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases options with rfl|rfl|rfl|rfl
    · exact notOdd.1
    · exact notOdd.2
    · exact noEdge
    exact fun hit=>G.irrefl hit
  have oneMiss := (odd35OldMixedSix% Erdos556External.Odd39SixDetour.left_chords_absent)
    G P Q apart detour b (evenB 0 rfl).symm (evenB 2 rfl).symm (evenB 4 rfl).symm
  have fiveMiss := (odd35OldMixedSix% Erdos556External.Odd39SixDetour.right_chords_absent)
    G P Q apart detour b (evenB 2 rfl).symm (evenB 4 rfl).symm (evenB 6 rfl).symm
  have oneCap := (odd35OldMixedSix% Erdos556External.Odd39SixDetour.three_missing)
    G Q 1 3 5 (by decide) (by decide) (by decide) oneMiss.1 oneMiss.2
  have threeCap := (odd35OldMixedSix% Erdos556External.Odd39SixDetour.three_missing)
    G Q 3 1 5 (by decide) (by decide) (by decide)
    (fun edge=>oneMiss.1 edge.symm) (fun edge=>fiveMiss.1 edge.symm)
  have bSparse := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
    T noLift b.val b.property
  change 2*contacts Q b.val.val≤8 at bSparse
  have bCap : contacts Q b.val.val≤4 := by omega
  let carrier : List (Outside P) :=
    [T.vertex 3,T.vertex 4,b.val,T.vertex 0,c.val,T.vertex 2,T.vertex 1]
  have nod : carrier.Nodup := by
    simp [carrier,List.nodup_cons,tDistinct,bFresh,cFresh,fun k=>(bFresh k).symm,
      fun k=>(cFresh k).symm,different]
  have walk : Erdos556Splices.Chain (outsideEdge P) carrier :=
    .cons (Q.step 3) (.cons (evenB 4 rfl) (.cons (evenB 0 rfl).symm (.cons c0
      (.cons c2.symm (.cons (Q.step 1).symm (.single _))))))
  let C : Path (outsideEdge P) 7 := Erdos556.IndexedPaths.ofList carrier ⟨nod,walk⟩ rfl
  let label (r : Fin 4) : Fin 7 := if r=0 then 6 else if r=1 then 0 else if r=2 then 2 else 4
  have labelInj : Function.Injective label := by decide +kernel
  have physical (r : Fin 4) : (B r).val=(C.vertex (label r)).val := by
    have cases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> rfl
  have pBound : fourSum (fun r=>contacts P (B r).val)≤p+7 := by
    have kept := odd35OldMixedFamily%
      (fun _ _ e=>e.symm) P (forgetOutside P C) (fun i j=>(C.vertex j).property i)
      standard (fun r=>(B r).val) label labelInj (fun i=>(physical i).symm)
    omega
  have total := four_split G minimum P Q apart B
  have order := split_order G P Q apart
  change Fintype.card V=p+6+2+Fintype.card Z at order
  unfold fourSum at total
  dsimp only at total
  rw [exterior_rows G P Q apart B 0,exterior_rows G P Q apart B 1,
    exterior_rows G P Q apart B 2,exterior_rows G P Q apart B 3] at total
  change 4*δ≤fourSum (fun r=>contacts P (B r).val)+
    (contacts Q (Q.vertex 1)+contacts Q (Q.vertex 3)+contacts Q b.val.val+contacts Q c.val.val)+
    (Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
      Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) at total
  have accounted : Fintype.card Z≤1+
      Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
        Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z} := by omega
  let OnceFree := {z : Z // z≠b}
  let Free := {z : Z // z≠b ∧ z≠c}
  have lostB : Fintype.card OnceFree<Fintype.card Z := by
    apply Fintype.card_lt_of_injective_not_surjective (f:=Subtype.val) Subtype.val_injective
    intro onto
    obtain ⟨w,eq⟩ := onto b
    exact w.property eq
  let remove (x : Free) : OnceFree := ⟨x.val,x.property.1⟩
  have lostC : Fintype.card Free<Fintype.card OnceFree := by
    apply Fintype.card_lt_of_injective_not_surjective
      remove (fun _ _ eq=>Subtype.ext (congrArg (fun x : OnceFree=>x.val) eq))
    have cb : c≠b := fun eq=>different (congrArg Subtype.val eq.symm)
    intro onto
    obtain ⟨w,eq⟩ := onto ⟨c,cb⟩
    exact w.property.2 (congrArg Subtype.val eq)
  let freeRow (r : Fin 4) (z : Free) := row r z.val
  have count (i : Fin 4) : Fintype.card {z // freeRow i z}=Fintype.card {z // row i z} := by
    apply Fintype.card_congr
    exact
      { toFun := fun z=>⟨z.val.val,z.property⟩
        invFun := fun z=>⟨⟨z.val,⟨fun eq=>omitB i (eq ▸ z.property),fun eq=>omitC i (eq ▸ z.property)⟩⟩,z.property⟩
        left_inv := fun _=>rfl
        right_inv := fun _=>rfl }
  have enough : Fintype.card Free<
      Fintype.card {z // freeRow 0 z}+Fintype.card {z // freeRow 1 z}+
        Fintype.card {z // freeRow 2 z}+Fintype.card {z // freeRow 3 z} := by
    rw [count,count,count,count]
    omega
  obtain ⟨r,s,rs,w,first,second⟩ := one_common_neighbour freeRow enough
  let z := w.val
  have bz : b.val≠z.val := fun eq=>w.property.1 (Subtype.ext eq.symm)
  have cz : c.val≠z.val := fun eq=>w.property.2 (Subtype.ext eq.symm)
  let M := Odd36SixDetourMixedProfile.mask G Q c.val.val
  have masks := Odd35SixDetourMixedProfile.masks G Q b.val.val c.val.val
    oneMiss.1 oneMiss.2 c0.symm c2.symm
    (fun edge=>(notOneOrThree c c0 c2).1 edge.symm)
    (fun edge=>(notOneOrThree c c0 c2).2 edge.symm) bCap cCap heavy
  have carry (hit : List (Fin 4)) (recruit : ∀ i∈hit,row i z)
      (xs : List (Fin 10)) (ready : Odd36SixDetourMixedOrders.Fits M hit xs) : False := by
    apply detour
    exact Odd36SixDetourMixedRoutes.extend G P Q apart b c z different bz cz
      evenB c0 c2 M (fun i hi=>(Finset.mem_filter.mp hi).2) hit recruit xs ready
  rcases Odd35SixDetourMixedOrders.choose M masks.1 masks.2 with ⟨xs,ready⟩|fromGain
  · exact carry [] (fun _ empty=>(List.not_mem_nil empty).elim) xs ready
  obtain ⟨xs,ready⟩ := fromGain r s rs
  apply carry [r,s] _ xs ready
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with same|same
  · exact same.symm ▸ first
  exact same.symm ▸ second

theorem exclude_right {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+13≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b.val≠c.val)
    (evenB : ∀ j : Fin 7,j.val%2=0→G.Adj (Q.vertex j) b.val.val)
    (c4 : G.Adj (Q.vertex 4) c.val.val) (c6 : G.Adj (Q.vertex 6) c.val.val)
    (cCap : contacts Q c.val.val≤3)
    (heavy : 14<contacts Q b.val.val+contacts Q c.val.val+
      contacts Q (Q.vertex 4)+contacts Q (Q.vertex 5)) : False := by
  let symm : ∀ x y,G.Adj x y→G.Adj y x := fun _ _ h=>h.symm
  let reverse (j : Fin 7) : Fin 7 := ⟨6-j.val,by omega⟩
  let R : Path G.Adj 7 := PathExtension.reversed symm Q
  have apartR (i : Fin (p+1)) (j : Fin 7) : P.vertex i≠R.vertex j := apart i (reverse j)
  let bR : Exterior P R apartR := ⟨b.val,fun j=>b.property (reverse j)⟩
  let cR : Exterior P R apartR := ⟨c.val,fun j=>c.property (reverse j)⟩
  have paired (j : Fin 7) (even : j.val%2=0) : G.Adj (R.vertex j) bR.val.val := by
    change G.Adj (Q.vertex (reverse j)) b.val.val
    apply evenB
    change (6-j.val)%2=0
    omega
  have noR : ¬OutsideExtension P R := by
    rintro ⟨d,lo,hi,W,start,finish,away⟩
    apply detour
    refine ⟨d,lo,hi,PathExtension.reversed symm W,?_,?_,?_⟩
    · have index : (⟨6+d-0,by omega⟩ : Fin (6+d+1))=⟨6+d,by omega⟩ := Fin.ext (Nat.sub_zero _)
      change W.vertex ⟨6+d-0,by omega⟩=Q.vertex 0
      rw [index]
      exact finish.trans (show R.vertex ⟨6,by decide⟩=Q.vertex 0 from rfl)
    · have index : (⟨6+d-(6+d),by omega⟩ : Fin (6+d+1))=⟨0,by omega⟩ := Fin.ext (Nat.sub_self _)
      change W.vertex ⟨6+d-(6+d),by omega⟩=Q.vertex 6
      rw [index]
      exact start.trans (show R.vertex ⟨0,by decide⟩=Q.vertex 6 from rfl)
    intro i j
    exact away i ⟨6+d-j.val,by omega⟩
  have sizeCap : contacts R cR.val.val≤3 := by
    change contacts (PathExtension.reversed symm Q) c.val.val≤3
    rwa [PathExtension.contacts_reversed]
  have sizeLarge : 14<contacts R bR.val.val+contacts R cR.val.val+
      contacts R (R.vertex 1)+contacts R (R.vertex 2) := by
    change 14<contacts (PathExtension.reversed symm Q) b.val.val+
      contacts (PathExtension.reversed symm Q) c.val.val+
      contacts (PathExtension.reversed symm Q) (Q.vertex 5)+
      contacts (PathExtension.reversed symm Q) (Q.vertex 4)
    simp only [PathExtension.contacts_reversed]
    omega
  exact exclude_left G minimum margin P R apartR standard noR bR cR different paired c6 c4 sizeCap sizeLarge

#print axioms exclude_left
#print axioms exclude_right
end Erdos556External.Odd35SixDetourMixed
