module
public meta import Lean.PrivateName
import all Odd37MixedOrders
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Odd37SixDetourMixed
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd37MixedOrders (rowIndex oneWay permitted)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

macro "c75MixedFamily%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

private theorem outside_detour_from_order {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (w : Exterior P Q apart) (tag : Fin 8→Option (Fin 7)) (injective : Function.Injective tag)
    (first : tag 0=some 0) (last : tag 7=some 6)
    (chain : ∀ i : Fin 7,G.Adj ((tag i.castSucc).elim w.val.val Q.vertex)
      ((tag i.succ).elim w.val.val Q.vertex)) : OutsideExtension P Q := by
  let label (r : Option (Fin 7)) := r.elim w.val.val Q.vertex
  have distinct : Function.Injective label := by
    intro a b same
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j => exact (w.property j (Subtype.ext same.symm)).elim
    | some i =>
      cases b with
      | none => exact (w.property i (Subtype.ext same)).elim
      | some j => exact congrArg some (Q.injective same)
  let R : Path G.Adj (6+1+1) := ⟨label∘tag,distinct.comp injective,chain⟩
  refine ⟨1,by decide,by decide,R,congrArg label first,congrArg label last,?_⟩
  intro i j
  change P.vertex i≠label (tag j)
  cases tag j with
  | none => exact w.val.property i
  | some a => exact apart i a

private def listed (s : List (Option (Fin 7))) (i : Fin 8) : Option (Fin 7) := s[i.val]?.getD none

private theorem left_chords_absent {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q) (w : Exterior P Q apart)
    (w0 : G.Adj w.val.val (Q.vertex 0)) (w2 : G.Adj w.val.val (Q.vertex 2))
    (w4 : G.Adj w.val.val (Q.vertex 4)) :
    ¬G.Adj (Q.vertex 1) (Q.vertex 3) ∧ ¬G.Adj (Q.vertex 1) (Q.vertex 5) := by
  constructor
  · intro chord
    apply detour
    let f := listed [some 0,none,some 2,some 1,some 3,some 4,some 5,some 6]
    apply outside_detour_from_order G P Q apart w f (by decide +kernel) rfl rfl
    intro i
    have options : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact w0.symm
    · exact w2
    · exact (Q.step 1).symm
    · exact chord
    · exact Q.step 3
    · exact Q.step 4
    exact Q.step 5
  intro chord
  apply detour
  let f := listed [some 0,none,some 4,some 3,some 2,some 1,some 5,some 6]
  apply outside_detour_from_order G P Q apart w f (by decide +kernel) rfl rfl
  intro i
  have options : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact w0.symm
  · exact w4
  · exact (Q.step 3).symm
  · exact (Q.step 2).symm
  · exact (Q.step 1).symm
  · exact chord
  exact Q.step 5

private theorem right_chords_absent {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q) (w : Exterior P Q apart)
    (w2 : G.Adj w.val.val (Q.vertex 2)) (w4 : G.Adj w.val.val (Q.vertex 4))
    (w6 : G.Adj w.val.val (Q.vertex 6)) :
    ¬G.Adj (Q.vertex 5) (Q.vertex 3) ∧ ¬G.Adj (Q.vertex 5) (Q.vertex 1) := by
  constructor
  · intro chord
    apply detour
    let f := listed [some 0,some 1,some 2,some 3,some 5,some 4,none,some 6]
    apply outside_detour_from_order G P Q apart w f (by decide +kernel) rfl rfl
    intro i
    have options : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Q.step 0
    · exact Q.step 1
    · exact Q.step 2
    · exact chord.symm
    · exact (Q.step 4).symm
    · exact w4.symm
    exact w6
  intro chord
  apply detour
  let f := listed [some 0,some 1,some 5,some 4,some 3,some 2,none,some 6]
  apply outside_detour_from_order G P Q apart w f (by decide +kernel) rfl rfl
  intro i
  have options : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Q.step 0
  · exact chord.symm
  · exact (Q.step 4).symm
  · exact (Q.step 3).symm
  · exact (Q.step 2).symm
  · exact w2.symm
  exact w6

private theorem three_missing {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj (6+1))
    (i j k : Fin 7) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (a : ¬G.Adj (Q.vertex i) (Q.vertex j)) (b : ¬G.Adj (Q.vertex i) (Q.vertex k)) :
    contacts Q (Q.vertex i)≤4 := by
  classical
  let S := (Finset.univ : Finset (Fin 7)).filter (fun z=>G.Adj (Q.vertex i) (Q.vertex z))
  have sub : S⊆(((Finset.univ : Finset (Fin 7)).erase i).erase j).erase k := by
    intro z mem
    have edge := (Finset.mem_filter.mp mem).2
    exact Finset.mem_erase.mpr ⟨fun eq=>b (eq ▸ edge),
      Finset.mem_erase.mpr ⟨fun eq=>a (eq ▸ edge),
        Finset.mem_erase.mpr ⟨fun eq=>G.irrefl (eq ▸ edge),Finset.mem_univ _⟩⟩⟩
  have cap := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
        ⟨jk.symm,Finset.mem_erase.mpr ⟨ik.symm,Finset.mem_univ _⟩⟩),
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ij.symm,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at cap
  have card : S.card=contacts Q (Q.vertex i) := (Fintype.card_subtype _).symm
  omega


private def mixedRows {V : Type u} {edge : V→V→Prop} (T : Path edge 7) (b c : V) (i : Fin 4) : V :=
  if i=0 then T.vertex 1 else if i=1 then T.vertex 3 else if i=2 then b else c

private theorem realize_mixed {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (b c z : Exterior P Q apart) (bc : b.val≠c.val) (bz : b.val≠z.val) (cz : c.val≠z.val)
    (evenB : ∀ j : Fin 7,j.val%2=0→G.Adj b.val.val (Q.vertex j))
    (c0 : G.Adj c.val.val (Q.vertex 0)) (c2 : G.Adj c.val.val (Q.vertex 2))
    (atFour : Bool) (ce : G.Adj c.val.val (Q.vertex (if atFour then 4 else 6)))
    (allTwo : ∀ j : Fin 7,j≠2→G.Adj (Q.vertex 2) (Q.vertex j))
    (evenOne : ∀ j : Fin 7,j.val%2=0→G.Adj (Q.vertex 1) (Q.vertex j))
    (r s : Fin 4) (separate : r<s)
    (first : G.Adj (mixedRows (liftOutside P Q apart) b.val c.val r).val z.val.val)
    (second : G.Adj (mixedRows (liftOutside P Q apart) b.val c.val s).val z.val.val) :
    OutsideExtension P Q := by
  let T := liftOutside P Q apart
  let ext (i : Fin 3) : Outside P := if i=0 then b.val else if i=1 then c.val else z.val
  let label (i : Fin 10) : Outside P := Fin.addCases (m:=7) (n:=3) T.vertex ext i
  have extInj : Function.Injective ext := by
    intro i j eq
    have iAlt : i=0 ∨ i=1 ∨ i=2 := by omega
    have jAlt : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases iAlt with rfl|rfl|rfl <;> rcases jAlt with rfl|rfl|rfl <;>
      simp_all [ext,bc,bz,cz,Ne.symm bc,Ne.symm bz,Ne.symm cz]
  have outside (i : Fin 7) (j : Fin 3) : T.vertex i≠ext j := by
    have options : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases options with rfl|rfl|rfl
    · exact b.property i
    · exact c.property i
    exact z.property i
  have once : Function.Injective label := by
    intro i j
    refine Fin.addCases (m:=7) (n:=3) ?_ ?_ i <;> refine Fin.addCases (m:=7) (n:=3) ?_ ?_ j
    · intro b a eq
      have body : T.vertex a=T.vertex b := by simpa [label,Fin.addCases_left] using eq
      exact congrArg (Fin.castAdd 3) (T.injective body)
    · intro b a eq
      have body : T.vertex a=ext b := by simpa [label,Fin.addCases_left,Fin.addCases_right] using eq
      exact False.elim (outside a b body)
    · intro b a eq
      have body : T.vertex b=ext a := by simpa [label,Fin.addCases_left,Fin.addCases_right] using eq.symm
      exact False.elim (outside b a body)
    intro b a eq
    have body : ext a=ext b := by simpa [label,Fin.addCases_right] using eq
    exact congrArg (Fin.natAdd 7) (extInj body)
  have old (i : Fin 10) (small : i.val<7) : (label i).val=Q.vertex ⟨i.val,small⟩ := by
    have eq : i=(⟨i.val,small⟩ : Fin 7).castAdd 3 := Fin.ext rfl
    calc
      (label i).val = (label ((⟨i.val,small⟩ : Fin 7).castAdd 3)).val :=
        congrArg (fun j=>(label j).val) eq
      _ = Q.vertex ⟨i.val,small⟩ := by
        change ((Fin.addCases T.vertex ext ((⟨i.val,small⟩ : Fin 7).castAdd 3)) : Outside P).val =
          Q.vertex ⟨i.val,small⟩
        rw [Fin.addCases_left]
        rfl
  have x7 : label 7=b.val := rfl
  have x8 : label 8=c.val := rfl
  have x9 : label 9=z.val := rfl
  have actualRow (j : Fin 4) : label (rowIndex j)=mixedRows T b.val c.val j := by
    have options : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases options with rfl|rfl|rfl|rfl <;> rfl
  have realize (x y : Fin 10) (link : oneWay atFour r s x y) : G.Adj (label x).val (label y).val := by
    unfold oneWay at link
    rcases link with ⟨step,small⟩|⟨rfl,small,ne⟩|⟨rfl,small,even⟩|
      ⟨rfl,small,even⟩|⟨rfl,v⟩|⟨rfl,rfl|rfl⟩
    · rw [old x (by omega),old y small]
      let position : Fin 6 := ⟨x.val,by omega⟩
      have firstAt : (⟨position.val,by have h:=position.isLt;omega⟩ : Fin 7)=
          ⟨x.val,by omega⟩ := Fin.ext rfl
      have lastAt : (⟨position.val+1,by have h:=position.isLt;omega⟩ : Fin 7)=⟨y.val,small⟩ :=
        Fin.ext step
      have link := Q.step position
      rwa [firstAt,lastAt] at link
    · rw [old y small]
      have absent : (⟨y.val,small⟩ : Fin 7)≠2 := fun eq=>ne (Fin.ext (congrArg (fun t : Fin 7=>t.val) eq))
      exact allTwo _ absent
    · rw [old y small]
      exact evenOne _ even
    · rw [x7,old y small]
      exact evenB _ even
    · rcases v with rfl|rfl|rfl
      · rw [x8]
        exact c0
      · rw [x8]
        exact c2
      cases atFour
      · rw [x8]
        exact ce
      rw [x8]
      exact ce
    · rw [x9,actualRow]
      exact first.symm
    rw [x9,actualRow]
    exact second.symm
  obtain ⟨order,inj,start,finish,links⟩ := Odd37MixedOrders.choose atFour separate
  let R : Path G.Adj 8 :=
    { vertex := fun j=>(label (order j)).val
      injective := fun _ _ eq=>inj (once (Subtype.ext eq))
      step := by
        intro j
        rcases links j with left|right
        · exact realize _ _ left
        exact (realize _ _ right).symm }
  refine ⟨1,by decide,by decide,R,?_,?_,fun i j=>(label (order j)).property i⟩
  · change (label (order 0)).val=Q.vertex 0
    rw [start]
    rfl
  change (label (order 7)).val=Q.vertex 6
  rw [finish]
  rfl

theorem extend_left {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+15≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noStandard : ¬Extends P)
    (b c : Exterior P Q apart) (different : b.val≠c.val)
    (w0 : G.Adj b.val.val (Q.vertex 0)) (w2 : G.Adj b.val.val (Q.vertex 2))
    (w4 : G.Adj b.val.val (Q.vertex 4)) (w6 : G.Adj b.val.val (Q.vertex 6))
    (c0 : G.Adj c.val.val (Q.vertex 0)) (c2 : G.Adj c.val.val (Q.vertex 2))
    (cThree : G.Adj c.val.val (Q.vertex 4) ∨ G.Adj c.val.val (Q.vertex 5) ∨ G.Adj c.val.val (Q.vertex 6))
    (cCap : contacts Q c.val.val≤3)
    (allTwo : ∀ j : Fin 7,j≠2→G.Adj (Q.vertex 2) (Q.vertex j))
    (evenOne : ∀ j : Fin 7,j.val%2=0→G.Adj (Q.vertex 1) (Q.vertex j)) :
    OutsideExtension P Q := by
  classical
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  have eachEven (j : Fin 7) (even : j.val%2=0) : G.Adj b.val.val (Q.vertex j) := by
    have options : j=0 ∨ j=2 ∨ j=4 ∨ j=6 := by omega
    rcases options with rfl|rfl|rfl|rfl
    · exact w0
    · exact w2
    · exact w4
    exact w6
  have bFresh (j : Fin 7) : T.vertex j≠b.val := b.property j
  have cFresh (j : Fin 7) : T.vertex j≠c.val := c.property j
  have tDistinct (i j : Fin 7) (different : i≠j) : T.vertex i≠T.vertex j :=
    fun same=>different (T.injective same)
  by_cases five : G.Adj c.val.val (Q.vertex 5)
  · let order : List (Outside P) :=
      [T.vertex 0,T.vertex 1,T.vertex 2,c.val,T.vertex 5,T.vertex 4,b.val,T.vertex 6]
    have nod : order.Nodup := by
      simp [order,List.nodup_cons,tDistinct,bFresh,cFresh,fun k=>(bFresh k).symm,
        fun k=>(cFresh k).symm,different,Ne.symm different]
    have edge : Erdos556Splices.Chain (outsideEdge P) order :=
      .cons (Q.step 0) (.cons (Q.step 1) (.cons c2.symm (.cons five (.cons (Q.step 4).symm
        (.cons w4.symm (.cons w6 (.single _)))))))
    let R := Erdos556.IndexedPaths.ofList order ⟨nod,edge⟩ (by rfl : order.length=8)
    exact ⟨1,by decide,by decide,
      ⟨fun j=>(R.vertex j).val,fun _ _ eq=>R.injective (Subtype.ext eq),R.step⟩,
      rfl,rfl,fun i j=>(R.vertex j).property i⟩
  by_contra noDetour
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
  have opts : G.Adj c.val.val (Q.vertex 4) ∨ G.Adj c.val.val (Q.vertex 6) := by
    rcases cThree with l|m|r
    · exact Or.inl l
    · exact False.elim (five m)
    exact Or.inr r
  let atFour := decide (G.Adj c.val.val (Q.vertex 4))
  let ep : Fin 7 := if atFour then 4 else 6
  have eEven : ep.val%2=0 := by
    by_cases four : G.Adj c.val.val (Q.vertex 4) <;> simp [ep,atFour,four]
  have ce : G.Adj c.val.val (Q.vertex ep) := by
    rcases opts with first|second
    · have eq : atFour=true := decide_eq_true first
      simpa only [ep,eq,if_true] using first
    by_cases four : G.Adj c.val.val (Q.vertex 4)
    · have eq : atFour=true := decide_eq_true four
      simpa only [ep,eq,if_true] using four
    have eq : atFour=false := decide_eq_false four
    simpa only [ep,eq,Bool.false_eq_true,if_false] using second
  have no13and15 := left_chords_absent G P Q apart noDetour b w0 w2 w4
  have no53and51 := right_chords_absent G P Q apart noDetour b w2 w4 w6
  have oneCap : contacts Q (Q.vertex 1)≤4 :=
    three_missing G Q 1 3 5 (by decide) (by decide) (by decide) no13and15.1 no13and15.2
  have threeCap : contacts Q (Q.vertex 3)≤4 :=
    three_missing G Q 3 1 5 (by decide) (by decide) (by decide)
      (fun edge=>no13and15.1 edge.symm) (fun edge=>no53and51.1 edge.symm)
  have bCap := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P) T noLift b.val b.property
  change 2*contacts Q b.val.val≤8 at bCap
  let carrier : List (Outside P) := [T.vertex 1,T.vertex ep,c.val,T.vertex 0,b.val,T.vertex 2,T.vertex 3]
  have nod : carrier.Nodup := by
    cases flag : atFour <;>
      simp [carrier,ep,flag,List.nodup_cons,tDistinct,bFresh,cFresh,fun k=>(bFresh k).symm,
        fun k=>(cFresh k).symm,different,Ne.symm different]
  have walk : Erdos556Splices.Chain (outsideEdge P) carrier :=
    .cons (evenOne ep eEven) (.cons ce.symm (.cons c0 (.cons w0.symm (.cons w2
      (.cons (Q.step 2) (.single _))))))
  let C : Path (outsideEdge P) 7 := Erdos556.IndexedPaths.ofList carrier ⟨nod,walk⟩ rfl
  let B := mixedRows T b.val c.val
  let row (r : Fin 4) (z : Z) := G.Adj (B r).val z.val.val
  let label (r : Fin 4) : Fin 7 := if r=0 then 0 else if r=1 then 6 else if r=2 then 4 else 2
  have labelInj : Function.Injective label := by decide +kernel
  have physical (r : Fin 4) : (B r).val=(C.vertex (label r)).val := by
    have cases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> rfl
  have pBound : fourSum (fun r=>contacts P (B r).val)≤p+7 := by
    have kept := (c75MixedFamily% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ e=>e.symm) P (forgetOutside P C) (fun i j=>(C.vertex j).property i)
      noStandard (fun r=>(B r).val) label labelInj (fun i=>(physical i).symm)
    omega
  have total := four_split G minimum P Q apart B
  have order := split_order G P Q apart
  change Fintype.card V=p+6+2+Fintype.card Z at order
  unfold fourSum at total pBound
  dsimp only at total pBound
  rw [exterior_rows G P Q apart B 0,exterior_rows G P Q apart B 1,
    exterior_rows G P Q apart B 2,exterior_rows G P Q apart B 3] at total
  change _≤_+(contacts Q (Q.vertex 1)+contacts Q (Q.vertex 3)+contacts Q b.val.val+contacts Q c.val.val)+
    (Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+Fintype.card {z // row 2 z}+
      Fintype.card {z // row 3 z}) at total
  have rich : Fintype.card Z<
      Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+Fintype.card {z // row 2 z}+
        Fintype.card {z // row 3 z} := by omega
  obtain ⟨r,s,separate,z,first,second⟩ := one_common_neighbour row rich
  have notOneOrThree (w : Z) (e0 : G.Adj w.val.val (Q.vertex 0)) (e2 : G.Adj w.val.val (Q.vertex 2)) :
      ¬G.Adj (Q.vertex 1) w.val.val ∧ ¬G.Adj (Q.vertex 3) w.val.val := by
    constructor
    · intro hit
      exact noLift (CommonNeighborExtension.consecutive (edge:=outsideEdge P)
        (fun _ _ e=>e.symm) T w.val w.property 0 1 rfl e0 hit.symm)
    intro hit
    exact noLift (CommonNeighborExtension.consecutive (edge:=outsideEdge P)
      (fun _ _ e=>e.symm) T w.val w.property 2 3 rfl e2 hit.symm)
  have onlyB (i : Fin 4) (hit : row i b) : i=3 := by
    have notOdd := notOneOrThree b w0 w2
    have options : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases options with rfl|rfl|rfl|rfl
    · exact (notOdd.1 hit).elim
    · exact (notOdd.2 hit).elim
    · exact (G.irrefl hit).elim
    rfl
  have onlyC (i : Fin 4) (hit : row i c) : i=2 := by
    have notOdd := notOneOrThree c c0 c2
    have options : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases options with rfl|rfl|rfl|rfl
    · exact (notOdd.1 hit).elim
    · exact (notOdd.2 hit).elim
    · rfl
    exact (G.irrefl hit).elim
  have bz : b.val≠z.val := by
    intro eq
    have agree : b=z := Subtype.ext eq
    have left := onlyB r (agree.symm ▸ first)
    have right := onlyB s (agree.symm ▸ second)
    omega
  have cz : c.val≠z.val := by
    intro eq
    have agree : c=z := Subtype.ext eq
    have left := onlyC r (agree.symm ▸ first)
    have right := onlyC s (agree.symm ▸ second)
    omega
  exact noDetour (realize_mixed G P Q apart b c z different bz cz eachEven c0 c2 atFour ce
    allTwo evenOne r s separate first second)

#print axioms extend_left
end Erdos556External.Odd37SixDetourMixed
