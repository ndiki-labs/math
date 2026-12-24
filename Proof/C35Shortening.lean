module
public meta import Lean.PrivateName
import all CroppedDiagonalGapBudget
import all Erdos556External.ShortOutsideEight
import all Odd22TriangleShortenNine4
import all Odd22TriangleEndpointFourFan4
import Lean
import all Odd22TriangleAdvance
import all Odd27TriangleShortenEight5
import all Erdos556External.Even47Bicycle
import all C41TriangleThree
import all C41TriangleFour
import all C41TriangleFive
import all C41TriangleSix

-- C35TriangleShortenEight4
section
/-! Christian Hissibini, private. The short-path reduction at surplus 17 needed for the ramp starting at m=70. -/

namespace Erdos556External.C35TriangleShortenEight4
open SimpleGraph Erdos556.OddWindows PathExtension
open PathDoubleSweep (contacts)
open TwoPathExtension (Outside outsideEdge liftOutside outsideContacts)
open ThreeSegmentFan (Exterior)
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 0

macro "c35TriangleEightFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortOutsideEight name.getId))

private abbrev Band := (c35TriangleEightFact% Erdos556External.ShortOutsideEight.Band)

private def reversed {V : Type u} {q : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1)) :
    Path G.Adj (q+1) :=
  ⟨fun i=>Q.vertex ⟨q-i.val,by omega⟩,fun a b eq=>by
    have same := congrArg Fin.val (Q.injective eq)
    change q-a.val=q-b.val at same
    apply Fin.ext
    have ha:=a.isLt;have hb:=b.isLt
    omega,fun a=>by
    let k : Fin q := ⟨q-1-a.val,by have ha:=a.isLt;omega⟩
    have first : k.castSucc=(⟨q-a.succ.val,by omega⟩ : Fin (q+1)) :=
      Fin.ext (by change q-1-a.val=q-(a.val+1);omega)
    have last : k.succ=(⟨q-a.castSucc.val,by omega⟩ : Fin (q+1)) :=
      Fin.ext (by change q-1-a.val+1=q-a.val;have ha:=a.isLt;omega)
    have edge := (Q.step k).symm
    change G.Adj (Q.vertex k.succ) (Q.vertex k.castSucc) at edge
    rw [first,last] at edge
    exact edge⟩

private theorem no_nine {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimumDegree : ∀ v,δ≤TwoPathExtension.degree G.Adj v)
    (margin : Fintype.card V+4≤4*δ) (pathLong : 11≤p) (strong : 30≤δ) (roof : p≤31)
    (triangleFree : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (T : Path G.Adj 10) (noP : ∀ i j,P.vertex i≠T.vertex j)
    (absent : ¬Extends P) (orient : G.Adj (T.vertex 1) (T.vertex 9) ∨ ¬G.Adj (T.vertex 0) (T.vertex 8))
    (minimal : ∀ r : Nat,r<9 → ¬(shortFact% Erdos556External.ShortOutsidePath.Eligible)
        G.Adj (fun v=>∀ i,P.vertex i≠v) (T.vertex 0) (T.vertex 9) r) : False := by
  classical
  have inside j i := noP i j
  have first : T.vertex 0=T.vertex 0 := rfl
  have last : T.vertex 9=T.vertex 9 := rfl
  let pick:Fin 4 → Fin 10:=fun a=>⟨3*a.val,by have h:=a.isLt;omega⟩
  have pickInj:Function.Injective pick := by
    intro a b same
    have values:=congrArg Fin.val same
    change 3*a.val=3*b.val at values
    exact Fin.ext (by omega)
  let CP:Fin 4 → Nat:=fun r=>contacts P (T.vertex (pick r))
  let CQ:Fin 4 → Nat:=fun r=>contacts T (T.vertex (pick r))
  let lifted:=liftOutside P T noP
  let Z:=Exterior P T noP
  let W:Fin 4 → Outside P:=fun r=>⟨T.vertex (pick r),fun i=>noP i _⟩
  let CZ:Fin 4 → Nat:=fun r=>outsideContacts lifted (W r)
  have pBound:(∑r:Fin 4,CP r)+4 ≤ p+10 := by
    have ordered : StrictMono pick := by
      intro a b less
      change 3*a.val < 3*b.val
      exact Nat.mul_lt_mul_of_pos_left less (by decide)
    have pay := CroppedDiagonalGapBudget.selected G P T noP absent pick ordered
    have enough : 4≤(p+9+1)/(4+1) := by omega
    change (∑r:Fin 4,CP r)+(p+9+1)/(4+1) ≤ p+9+1 at pay
    omega
  let neighbors (r : Fin 4) := Finset.univ.filter (fun j : Fin 10=>G.Adj (T.vertex (pick r)) (T.vertex j))
  let allowedBand (r : Fin 4) := Finset.univ.filter (fun j : Fin 10=>Band (3*r.val) j.val ∧ Band j.val (3*r.val))
  have subset (r : Fin 4) : neighbors r⊆allowedBand r := by
    intro j member
    have edge : G.Adj (T.vertex (pick r)) (T.vertex j) := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (c35TriangleEightFact% Erdos556External.ShortOutsideEight.neighbor_band)
        G T first last inside minimal (pick r) j edge,
      (c35TriangleEightFact% Erdos556External.ShortOutsideEight.neighbor_band)
        G T first last inside minimal j (pick r) edge.symm⟩
  have physical (r : Fin 4) : CQ r=(neighbors r).card :=
    (fanFact% Erdos556External.TwoPathExtension.filter_card) _
  have qEach (r : Fin 4) : CQ r≤(if r=0 ∨ r=3 then 3 else 2) := by
    have finiteIndices : ∀ r : Fin 4, (allowedBand r).card≤(if r=0 ∨ r=3 then 3 else 2) := by decide +kernel
    exact (physical r).trans_le ((Finset.card_le_card (subset r)).trans (finiteIndices r))
  have qFirst : CQ 0≤2 := by
    obtain ⟨missing,inBand,absent⟩ : ∃ j∈allowedBand 0,¬G.Adj (T.vertex (pick 0)) (T.vertex j) := by
      by_cases atEight : G.Adj (T.vertex (pick 0)) (T.vertex 8)
      · refine ⟨9,by decide,?_⟩
        intro atNine
        exact triangleFree _ _ _ atEight atNine (T.step (8 : Fin 9))
      · exact ⟨8,by decide,atEight⟩
    have sub : neighbors 0⊆(allowedBand 0).erase missing := by
      intro j contains
      have edge : G.Adj (T.vertex (pick 0)) (T.vertex j) := (Finset.mem_filter.mp contains).2
      exact Finset.mem_erase.mpr ⟨fun eq=>absent (eq ▸ edge),subset 0 contains⟩
    have count := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem inBand,show (allowedBand 0).card=3 by decide] at count
    exact (physical 0).trans_le count
  have qLast : CQ 3≤2 := by
    obtain ⟨missing,inBand,absent⟩ : ∃ j∈allowedBand 3,¬G.Adj (T.vertex (pick 3)) (T.vertex j) := by
      by_cases atZero : G.Adj (T.vertex (pick 3)) (T.vertex 0)
      · refine ⟨1,by decide,?_⟩
        intro atOne
        exact triangleFree _ _ _ atZero atOne (T.step (0 : Fin 9))
      · exact ⟨0,by decide,atZero⟩
    have sub : neighbors 3⊆(allowedBand 3).erase missing := by
      intro j contains
      have edge : G.Adj (T.vertex (pick 3)) (T.vertex j) := (Finset.mem_filter.mp contains).2
      exact Finset.mem_erase.mpr ⟨fun eq=>absent (eq ▸ edge),subset 3 contains⟩
    have count := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem inBand,show (allowedBand 3).card=3 by decide] at count
    exact (physical 3).trans_le count
  have split (r:Fin 4):δ ≤ CP r+CQ r+CZ r := by
    have lower:=minimumDegree (T.vertex (pick r))
    have equality:=ShortWindowDetours.two_path_degree_split G P T noP (W r)
    change TwoPathExtension.degree G.Adj (T.vertex (pick r))=CP r+CQ r+CZ r at equality
    omega
  have physicalOrder:Fintype.card V=p+11+Fintype.card Z := by
    have first:=TwoPathExtension.card_outside P
    have second:=TwoPathExtension.card_outside lifted
    simp only [Fintype.card_eq_nat_card] at first second ⊢
    change Nat.card (Outside P)=10+Nat.card Z at second
    omega
  let row (r : Fin 4) (z : Z) : Prop := G.Adj (T.vertex (pick r)) z.val.val
  let S (r : Fin 4) : Finset Z := Finset.univ.filter (row r)
  have edgeAt {r : Fin 4} {z : Z} (member : z∈S r) : row r z := (Finset.mem_filter.mp member).2
  have onlyEnds (a b : Fin 4) (ordered : a.val<b.val) (z : Z)
      (ea : row a z) (eb : row b z) : a=0 ∧ b=3 := by
    have cannot : ¬3*b.val+1≤9+3*a.val := by
      intro room
      have offT : ∀ j,T.vertex j≠z.val.val := by
        intro j same
        exact z.property j (Subtype.ext same)
      obtain ⟨r,_,lo,sh,R,start,finish,support⟩ := PathSegmentSplice.fresh_shortcut T (pick a) (pick b)
        (by dsimp only [pick];omega) (by simpa only [pick] using room) z.val.val offT ea eb.symm
      apply minimal r sh
      refine ⟨lo,R,start.trans first,finish.trans last,?_⟩
      intro t i
      rcases support t with ⟨j,same⟩ | same
      · rw [same];exact noP i j
      · rw [same];exact z.val.property i
    have aa := a.isLt
    have bb := b.isLt
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  have empty {a b : Fin 4} (ordered : a.val<b.val) (notEnds : ¬(a=0 ∧ b=3)) :
      (S a∩S b).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z member
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp member
    exact notEnds (onlyEnds a b ordered z (edgeAt ha) (edgeAt hb))
  have endCap : (S 0∩S 3).card≤3 := by
    by_contra large
    let C := {z : Z // z∈S 0∩S 3}
    have size : Fintype.card C=(S 0∩S 3).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
    obtain ⟨e⟩ : Nonempty (Fin 4 ↪ C) :=
      Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,size] using (show 4≤(S 0∩S 3).card by omega))
    let x : Outside P := ⟨T.vertex 0,fun i=>noP i _⟩
    let y : Outside P := ⟨T.vertex 9,fun i=>noP i _⟩
    have different : x≠y := by
      intro same
      have eq : (0 : Fin 10)=9 := T.injective (congrArg Subtype.val same)
      exact (by decide : (0 : Fin 10)≠9) eq
    let w (r : Fin 4) : Outside P := (e r).val.val
    have injective : Function.Injective w := fun _ _ same=>e.injective (Subtype.ext (Subtype.ext same))
    have firstEdges (r : Fin 4) : G.Adj x.val (w r).val :=
      edgeAt (Finset.mem_inter.mp (e r).property).1
    have lastEdges (r : Fin 4) : G.Adj y.val (w r).val :=
      edgeAt (Finset.mem_inter.mp (e r).property).2
    obtain ⟨R,start,finish,support⟩ := Odd22TriangleEndpointFourFan4.short_four G minimumDegree margin (by omega) triangleFree P absent
      x y different w injective firstEdges lastEdges
    exact minimal 4 (by omega) ⟨by omega,R,start.trans first,finish.trans last,fun j i=>support i j⟩
  have counted (r : Fin 4) : CZ r=(S r).card := by
    have carried := ShortWindowDetours.exterior_contacts G P T noP (W r)
    change CZ r=Nat.card {z : Z // row r z} at carried
    exact carried.trans (Nat.card_eq_fintype_card.trans ((fanFact% Erdos556External.TwoPathExtension.filter_card) (row r)))
  have count := (fanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
  have unionBound : (((S 0∪S 1)∪S 2)∪S 3).card≤Fintype.card Z := Finset.card_le_univ _
  have c01 := empty (a := 0) (b := 1) (by decide) (by decide)
  have c02 := empty (a := 0) (b := 2) (by decide) (by decide)
  have c12 := empty (a := 1) (b := 2) (by decide) (by decide)
  have c13 := empty (a := 1) (b := 3) (by decide) (by decide)
  have c23 := empty (a := 2) (b := 3) (by decide) (by decide)
  have h0:=split 0
  have h1:=split 1
  have h2:=split 2
  have h3:=split 3
  have q0:=qFirst
  have q1:=qEach 1
  have q2:=qEach 2
  have q3:=qLast
  rw [(c35TriangleEightFact% Erdos556External.ShortOutsideEight.sum_four)] at pBound
  rw [←counted 0,←counted 1,←counted 2,←counted 3] at count
  simp at q1 q2 q3
  have share : 0<(S 0∩S 3).card := by omega
  obtain ⟨z,inIntersection⟩ := Finset.card_pos.mp share
  obtain ⟨leftZ,rightZ⟩ := Finset.mem_inter.mp inIntersection
  have zLeft := edgeAt leftZ
  have zRight := edgeAt rightZ
  have newSupport : (∑r:Fin 4,CP r)+4≤p+9 := by
    let order := [T.vertex 3,T.vertex 2,T.vertex 1,T.vertex 0,z.val.val,
      T.vertex 9,T.vertex 8,T.vertex 7,T.vertex 6]
    have fresh (j : Fin 10) : T.vertex j≠z.val.val := fun eq=>z.property j (Subtype.ext eq)
    have once : order.Nodup := by
      simp [order,List.nodup_cons,T.injective.eq_iff,fresh,fun j=>(fresh j).symm]
    have edges : Erdos556Splices.Chain G.Adj order :=
      .cons (T.step 2).symm (.cons (T.step 1).symm (.cons (T.step 0).symm
        (.cons zLeft (.cons zRight.symm (.cons (T.step 8).symm (.cons (T.step 7).symm
          (.cons (T.step 6).symm (.single _))))))))
    let R : Path G.Adj 9 := Erdos556.IndexedPaths.ofList order ⟨once,edges⟩ rfl
    have disjoint (i : Fin (p+1)) (j : Fin 9) : P.vertex i≠R.vertex j := by
      have mem : R.vertex j∈order := List.getElem_mem _
      simp only [order,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with eq|eq|eq|eq|eq|eq|eq|eq|eq <;> rw [eq]
      · exact noP i 3
      · exact noP i 2
      · exact noP i 1
      · exact noP i 0
      · exact z.val.property i
      · exact noP i 9
      · exact noP i 8
      · exact noP i 7
      exact noP i 6
    let atIndex (r : Fin 4) : Fin 9 := [3,0,8,5][r.val]
    have onceIndex : Function.Injective atIndex := by decide +kernel
    have uses (r : Fin 4) : R.vertex (atIndex r)=T.vertex (pick r) := by fin_cases r <;> rfl
    let row : Fin 4→Fin 9 := fun r=>[0,3,5,8][r.val]
    have ordered : StrictMono row := by decide +kernel
    have pay := CroppedDiagonalGapBudget.selected G P R disjoint absent row ordered
    rw [(c35TriangleEightFact% Erdos556External.ShortOutsideEight.sum_four)] at pay ⊢
    have a : R.vertex (row 0)=T.vertex (pick 1) := uses 1
    have b : R.vertex (row 1)=T.vertex (pick 0) := uses 0
    have c : R.vertex (row 2)=T.vertex (pick 3) := uses 3
    have d : R.vertex (row 3)=T.vertex (pick 2) := uses 2
    rw [a,b,c,d] at pay
    change CP 1+CP 0+CP 3+CP 2+(p+8+1)/(4+1)≤p+8+1 at pay
    have four : 4≤(p+8+1)/(4+1) := by omega
    omega
  rw [(c35TriangleEightFact% Erdos556External.ShortOutsideEight.sum_four)] at newSupport
  by_cases chord : G.Adj (T.vertex 1) (T.vertex 9)
  swap
  · have offZero : ¬G.Adj (T.vertex (pick 3)) (T.vertex 0) :=
      fun edge => triangleFree z.val.val _ _ zRight.symm zLeft.symm edge
    have positions : allowedBand 3=({0,1,8} : Finset (Fin 10)) := by decide +kernel
    have sub : neighbors 3⊆({8} : Finset (Fin 10)) := by
      intro j hj
      have hit := subset 3 hj
      rw [positions] at hit
      simp only [Finset.mem_insert,Finset.mem_singleton] at hit ⊢
      have edge := (Finset.mem_filter.mp hj).2
      rcases hit with rfl|rfl|last
      · exact (offZero edge).elim
      · exact (chord edge.symm).elim
      exact last
    have last : CQ 3≤1 := (physical 3).trans_le ((Finset.card_le_card sub).trans_eq (by decide))
    have notMirror := orient.resolve_left chord
    have beforeSub : neighbors 0⊆({1} : Finset (Fin 10)) := by
      intro j mem
      have possible := subset 0 mem
      change j∈({1,8,9} : Finset (Fin 10)) at possible
      simp only [Finset.mem_insert,Finset.mem_singleton] at possible ⊢
      have edge := (Finset.mem_filter.mp mem).2
      rcases possible with rfl|rfl|rfl
      · rfl
      · exact (notMirror edge).elim
      exact (offZero edge.symm).elim
    have first : CQ 0≤1 := (physical 0).trans_le ((Finset.card_le_card beforeSub).trans_eq (by decide))
    omega
  let w : Outside P := ⟨T.vertex 2,fun j=>noP j 2⟩
  have degreeW := minimumDegree w.val
  have pathW := BicycleLengthBound.contacts_sparse G P absent w.val w.property
  have innerW := Odd33TriangleDouble9.charge_one G T w.val triangleFree
  have splitW := ShortWindowDetours.two_path_degree_split G P T noP w
  change TwoPathExtension.degree G.Adj w.val=contacts P w.val+contacts T w.val+outsideContacts lifted w at splitW
  have rawW := ShortWindowDetours.exterior_contacts G P T noP w
  change outsideContacts lifted w=Nat.card {x : Z // G.Adj w.val x.val.val} at rawW
  let bank : Finset Z := Finset.univ.filter (fun x=>G.Adj w.val x.val.val)
  have bankCount : Nat.card {x : Z // G.Adj w.val x.val.val}=bank.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype bank (fun _=>by simp [bank])
  rw [bankCount] at rawW
  have abundant : 2≤bank.card := by omega
  have uncovered (spare : Z) (link : G.Adj (T.vertex (2 : Fin 10)) spare.val.val) :
      spare∉(((S 0∪S 1)∪S 2)∪S 3) := by
    have outsideT (j : Fin 10) : T.vertex j≠spare.val.val :=
      fun equal=>spare.property j (Subtype.ext equal)
    have splice (b : Fin 10) (far : 2+3≤b.val)
        (bLeft : G.Adj (T.vertex b) spare.val.val) : False := by
      have room := b.isLt
      obtain ⟨r,_,lo,sh,R,start,stop,support⟩ := PathSegmentSplice.fresh_shortcut T (2 : Fin 10) b
        (by change 2+3≤b.val; exact far) (by change b.val+1≤9+2; omega) spare.val.val outsideT link bLeft.symm
      apply minimal r sh
      refine ⟨lo,R,start.trans first,stop.trans last,?_⟩
      intro j i
      rcases support j with ⟨k,equal⟩|equal
      · rw [equal]
        exact noP i k
      · rw [equal]
        exact spare.val.property i
    have noZero : ¬row 0 spare := by
      intro existsEdge
      let order := [T.vertex 0,spare.val.val,T.vertex 2,T.vertex 1,T.vertex 9]
      have once : order.Nodup := by
        simp [order,List.nodup_cons,T.injective.eq_iff,outsideT,fun j=>(outsideT j).symm]
      have edges : Erdos556Splices.Chain G.Adj order := .cons existsEdge
        (.cons link.symm (.cons (T.step 1).symm (.cons chord (.single _))))
      let R : Path G.Adj 5 := Erdos556.IndexedPaths.ofList order ⟨once,edges⟩ rfl
      apply minimal 4 (by decide)
      refine ⟨by decide,R,first,last,?_⟩
      intro j i
      have mem : R.vertex j∈order := List.getElem_mem _
      simp only [order,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with eq|eq|eq|eq|eq <;> rw [eq]
      · exact noP i 0
      · exact spare.val.property i
      · exact noP i 2
      · exact noP i 1
      exact noP i 9
    have noOne : ¬row 1 spare := by
      intro edge
      exact triangleFree spare.val.val _ _ link.symm edge.symm (T.step 2)
    have noTwo : ¬row 2 spare := fun edge=>splice 6 (by decide) edge
    have noThree : ¬row 3 spare := fun edge=>splice 9 (by decide) edge
    simp only [S,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,not_or]
    exact ⟨⟨⟨noZero,noOne⟩,noTwo⟩,noThree⟩
  have separate : Disjoint bank (((S 0∪S 1)∪S 2)∪S 3) := by
    apply Finset.disjoint_left.mpr
    intro x hx
    exact uncovered x ((Finset.mem_filter.mp hx).2)
  have extra := Finset.card_le_univ (bank∪(((S 0∪S 1)∪S 2)∪S 3))
  rw [Finset.card_union_of_disjoint separate] at extra
  omega

theorem shorten_eight {V:Type u} [Fintype V] {p q δ:Nat} (G:SimpleGraph V)
    (minimumDegree:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4 ≤ 4*δ) (pathLong : 11≤p) (strong : 30≤δ) (roof : p≤31)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (long:3 ≤ q)
    (apart:∀i j,P.vertex i≠Q.vertex j) (absent:¬Extends P):
    ∃r:Nat,3 ≤ r ∧ r ≤ 8 ∧ ∃R:Path G.Adj (r+1),
      R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
      ∀i j,P.vertex i≠R.vertex j := by
  classical
  let allowed:V → Prop:=fun v=>∀i,P.vertex i≠v
  have inhabit:∃k,(shortFact% Erdos556External.ShortOutsidePath.Eligible) G.Adj allowed
      (Q.vertex ⟨0,by omega⟩) (Q.vertex ⟨q,by omega⟩) k:=⟨q,long,Q,rfl,rfl,fun j i=>apart i j⟩
  obtain ⟨k,⟨lower,T,first,last,inside⟩,minimal⟩:=
    (shortFact% Erdos556External.ShortOutsidePath.recruit_minimum) inhabit
  have noP:∀i j,P.vertex i≠T.vertex j:=fun i j=>inside j i
  have cap:k ≤ 9 := by
    by_contra large
    obtain ⟨r,lo,hi,R,start,finish,support⟩:=Odd22TriangleShortenNine4.shorten_nine
      G triangleFree minimumDegree margin pathLong P T lower noP absent
    exact minimal r (by omega) ⟨lo,R,start.trans first,finish.trans last,fun j i=>support i j⟩
  refine ⟨k,lower,?_,T,first,last,noP⟩
  by_contra tooLong
  have nine:k=9:=by omega
  subst k
  have locallyMinimal : ∀ r : Nat,r<9 → ¬(shortFact% Erdos556External.ShortOutsidePath.Eligible)
      G.Adj (fun v=>∀ i,P.vertex i≠v) (T.vertex 0) (T.vertex 9) r := by
    rintro r less ⟨lo,R,start,finish,support⟩
    exact minimal r less ⟨lo,R,start.trans first,finish.trans last,support⟩
  by_cases chord : G.Adj (T.vertex 1) (T.vertex 9)
  · exact no_nine G minimumDegree margin pathLong strong roof triangleFree P T noP absent
      (.inl chord) locallyMinimal
  by_cases mirror : G.Adj (T.vertex 0) (T.vertex 8)
  swap
  · exact no_nine G minimumDegree margin pathLong strong roof triangleFree P T noP absent
      (.inr mirror) locallyMinimal
  let U := reversed G T
  have support : ∀ i j,P.vertex i≠U.vertex j := fun i j=>noP i _
  have revChord : G.Adj (U.vertex 1) (U.vertex 9) := mirror.symm
  refine no_nine G minimumDegree margin pathLong strong roof triangleFree P U support absent
    (.inl revChord) ?_
  rintro r less ⟨long,R,start,finish,allowed⟩
  let W := reversed G R
  have fromFirst : W.vertex ⟨0,by omega⟩=T.vertex 0 := by
    change R.vertex ⟨r-0,by omega⟩=T.vertex 0
    simpa [U,reversed] using finish
  have toLast : W.vertex ⟨r,by omega⟩=T.vertex 9 := by
    change R.vertex ⟨r-r,by omega⟩=T.vertex 9
    simpa [U,reversed] using start
  exact locallyMinimal r less ⟨long,W,fromFirst,toLast,fun j=>allowed _⟩

#print axioms shorten_eight
end Erdos556External.C35TriangleShortenEight4
end

-- C35TriangleClose
section
/-! Christian Hissibini, private candidate. Consume the actual
adaptive block and its disjoint routes at the selected order. -/
namespace Erdos556External.C35TriangleClose

open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension Even47Bicycle
set_option autoImplicit false

private theorem consume {V : Type} [Fintype V] {δ p q span : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (margin : Fintype.card V+4≤4*δ)
    (pathLong : 11≤p) (stock : p+27≤2*δ)
    (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z) (qLong : 3≤q)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (shorten : ∀ {q : Nat},3≤q → ∀ Q : Path G.Adj (q+1),
      (∀ i j,P.vertex i≠Q.vertex j) → ¬Extends P →
      ∃ r,3≤r ∧ r≤8 ∧ ∃ R : Path G.Adj (r+1),
        R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
        R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
        ∀ i j,P.vertex i≠R.vertex j)
    (apart : ∀ a b, P.vertex a≠Q.vertex b)
    (longer : ∀ r : Nat,7≤r → r+2≤span → ∀ R : Path G.Adj (r+1),
      (∀ a b,P.vertex a≠R.vertex b) → Extends P ∨ OutsideExtension P R)
    (i j : Fin (p+1)) (separated : i.val+8≤j.val) (near : j.val≤ i.val+span)
    (enter : G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave : G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)) : Extends P := by
  classical
  by_contra noStandard

  let target := j.val-i.val
  have lower : 8≤target := by dsimp only [target];omega
  have upper : target≤span := by dsimp only [target];omega
  let eligible (r : Nat) : Prop := 3≤r ∧ ∃ R : Path G.Adj (r+1),
    R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
    R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
    ∀ a b,P.vertex a≠R.vertex b
  obtain ⟨short,qLow,qHigh,S,first,last,fresh⟩ :=
    shorten qLong Q apart noStandard
  have possible : eligible short := ⟨qLow,S,first,last,fresh⟩
  let length := Nat.findGreatest eligible target
  have within : length≤target := Nat.findGreatest_le _
  obtain ⟨long,R,start,finish,newApart⟩ : eligible length :=
    Nat.findGreatest_spec (P := eligible) (m := short) (n := target) (by omega) possible
  have nearEnough : target-1≤length := by
    by_contra shortPath
    have extension : Extends P ∨ OutsideExtension P R := by
      by_cases small : length≤6
      · by_cases exactSix : length=6
        · generalize valueEq : length = len at R newApart exactSix ⊢
          clear valueEq
          subst len
          exact C41TriangleSix.extend G minimum margin (by omega) stock free P R newApart
        by_cases exactFour : length=4
        · generalize valueEq : length = len at R newApart exactFour ⊢
          clear valueEq
          subst len
          exact C41TriangleFour.extend G minimum margin (by omega) stock free P R newApart
        by_cases exactFive : length=5
        · generalize valueEq : length = len at R newApart exactFive ⊢
          clear valueEq
          subst len
          exact C41TriangleFive.extend G minimum margin (by omega) stock free P R newApart
        have exactThree : length=3 := by omega
        generalize valueEq : length = len at R newApart exactThree ⊢
        clear valueEq
        subst len
        exact C41TriangleThree.extend G minimum margin (by omega) stock free P R newApart
      exact longer length (by omega) (by omega) R newApart
    rcases extension with ready | outside
    · exact noStandard ready
    obtain ⟨d,one,two,U,uStart,uEnd,uApart⟩ := outside
    have eligibleLonger : eligible (length+d) :=
      ⟨by omega,U,uStart.trans start,uEnd.trans finish,uApart⟩
    have contradict : length+d≤length := Nat.le_findGreatest (by omega) eligibleLonger
    omega
  apply noStandard
  apply bridge_detour P R newApart i j (by omega) (by dsimp only [target] at within;omega)
    (by dsimp only [target] at nearEnough;omega)
  · rw [start]
    exact enter
  · rw [finish]
    exact leave

theorem close4 {V : Type} [Fintype V] {δ p q span : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (margin : Fintype.card V+4≤4*δ)
    (floor : 30≤δ) (ceiling : p≤31) (pathLong : 11≤p) (stock : p+27≤2*δ)
    (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z) (qLong : 3≤q)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (longer : ∀ r : Nat,7≤r → r+2≤span → ∀ R : Path G.Adj (r+1),
      (∀ a b,P.vertex a≠R.vertex b) → Extends P ∨ OutsideExtension P R)
    (i j : Fin (p+1)) (separated : i.val+8≤j.val) (near : j.val≤ i.val+span)
    (enter : G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave : G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)) : Extends P := by
  apply consume G minimum (by omega) pathLong stock free qLong P Q _ apart longer i j separated near enter leave
  intro n long R fresh absent
  exact C35TriangleShortenEight4.shorten_eight G minimum margin pathLong floor ceiling free P R long fresh absent

#print axioms close4

end Erdos556External.C35TriangleClose
end
