module
public meta import Lean.PrivateName
import all Erdos556External.ShortOutsideEight
import all Odd29TriangleShortenNine8
import all OddTriangleEndpointFourFan8
import Lean

/-! Christian Hissibini, private. The short-path reduction at surplus 17 needed for the ramp starting at m=70. -/

namespace Erdos556External.OddTriangleShortenEight8
open SimpleGraph Erdos556.OddWindows PathExtension
open PathDoubleSweep (contacts)
open TwoPathExtension (Outside outsideEdge liftOutside outsideContacts)
open ThreeSegmentFan (Exterior)
open scoped Classical
universe u
set_option autoImplicit false

macro "odd73TriangleEightFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortOutsideEight name.getId))

private abbrev Band := (odd73TriangleEightFact% Erdos556External.ShortOutsideEight.Band)

theorem shorten_eight {V:Type u} [Fintype V] {p q δ:Nat} (G:SimpleGraph V)
    (minimumDegree:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+8 ≤ 4*δ)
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
  have noTwo:¬∃R:Path G.Adj (p+3),
      R.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨p+2,by omega⟩=P.vertex ⟨p,by omega⟩ := by
    rintro ⟨R,start,finish⟩
    exact absent ⟨2,by omega,by omega,R,start,finish⟩
  have cap:k ≤ 9 := by
    by_contra large
    obtain ⟨r,lo,hi,R,start,finish,support⟩:=Odd29TriangleShortenNine8.shorten_nine
      (fun {_ _} e=>e.symm) (fun _ e=>G.irrefl e) triangleFree minimumDegree (by omega) P T lower noP noTwo
    exact minimal r (by omega) ⟨lo,R,start.trans first,finish.trans last,fun j i=>support i j⟩
  refine ⟨k,lower,?_,T,first,last,noP⟩
  by_contra tooLong
  have nine:k=9:=by omega
  subst k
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
  have pBound:(∑r:Fin 4,CP r) ≤ p+10 := by
    let D:=Σr:Fin 4,{i:Fin (p+1)//G.Adj (T.vertex (pick r)) (P.vertex i)}
    let E:={ij:Fin (p+1)×Fin 10//G.Adj (P.vertex ij.1) (T.vertex ij.2)}
    let f:D → E:=fun a=>⟨(a.2.val,pick a.1),a.2.property.symm⟩
    have inj:Function.Injective f := by
      rintro ⟨a,u⟩ ⟨b,v⟩ same
      have indices:=congrArg (fun z:E=>z.val.2) same
      have equal:a=b:=pickInj indices
      subst b
      have values:=congrArg (fun z:E=>z.val.1) same
      have eq:u=v:=Subtype.ext values
      cases eq
      rfl
    have bound:=Fintype.card_le_of_injective f inj
    have actual:(∑r:Fin 4,CP r) ≤ CombSweep.contactCount P T:=by
      simpa only [D,E,Fintype.card_sigma,CP,contacts,CombSweep.contactCount] using bound
    have upper:CombSweep.contactCount P T ≤ p+10 := by
      by_contra dense
      obtain ⟨R,start,finish,_⟩:=CombSweep.extend_two (fun {_ _} e=>e.symm) P T noP (by omega)
      exact noTwo ⟨R,start,finish⟩
    exact actual.trans upper
  let neighbors (r : Fin 4) := Finset.univ.filter (fun j : Fin 10=>G.Adj (T.vertex (pick r)) (T.vertex j))
  let allowedBand (r : Fin 4) := Finset.univ.filter (fun j : Fin 10=>Band (3*r.val) j.val ∧ Band j.val (3*r.val))
  have subset (r : Fin 4) : neighbors r⊆allowedBand r := by
    intro j member
    have edge : G.Adj (T.vertex (pick r)) (T.vertex j) := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (odd73TriangleEightFact% Erdos556External.ShortOutsideEight.neighbor_band)
        G T first last inside minimal (pick r) j edge,
      (odd73TriangleEightFact% Erdos556External.ShortOutsideEight.neighbor_band)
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
    obtain ⟨R,start,finish,support⟩ := OddTriangleEndpointFourFan8.short_four G minimumDegree margin triangleFree P absent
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
  rw [(odd73TriangleEightFact% Erdos556External.ShortOutsideEight.sum_four)] at pBound
  rw [←counted 0,←counted 1,←counted 2,←counted 3] at count
  simp at q1 q2 q3
  have share : 0<(S 0∩S 3).card := by omega
  obtain ⟨z,inIntersection⟩ := Finset.card_pos.mp share
  obtain ⟨leftZ,rightZ⟩ := Finset.mem_inter.mp inIntersection
  have zLeft := edgeAt leftZ
  have zRight := edgeAt rightZ
  have newSupport : (∑r:Fin 4,CP r)≤p+9 := by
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
    have upper := (fanFact% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ e=>e.symm) P R disjoint absent (fun r=>T.vertex (pick r)) atIndex onceIndex uses
    rw [(odd73TriangleEightFact% Erdos556External.ShortOutsideEight.sum_four)]
    exact upper
  rw [(odd73TriangleEightFact% Erdos556External.ShortOutsideEight.sum_four)] at newSupport
  have two : 2≤(S 0∩S 3).card := by omega
  let C := {z : Z // z∈S 0∩S 3}
  have cardC : Fintype.card C=(S 0∩S 3).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
  obtain ⟨assign⟩ : Nonempty (Fin 2 ↪ C) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,cardC] using two)
  have noChord : ¬G.Adj (T.vertex 0) (T.vertex 9) := by
    intro chord
    have pair := Finset.mem_inter.mp (assign 0).property
    exact triangleFree (T.vertex 0) (T.vertex 9) (assign 0).val.val.val
      chord (edgeAt pair.1) (edgeAt pair.2)
  have hit (r : Fin 4) (full : CQ r=2) (j k : Fin 10)
      (site : j∈allowedBand r) (other : k∈allowedBand r) (different : j≠k)
      (noEdge : ¬G.Adj (T.vertex (pick r)) (T.vertex k))
      (size : (allowedBand r).card=3) : G.Adj (T.vertex (pick r)) (T.vertex j) := by
    by_contra missing
    have narrower : neighbors r⊆((allowedBand r).erase k).erase j := by
      intro l present
      have edge := (Finset.mem_filter.mp present).2
      exact Finset.mem_erase.mpr ⟨fun eq=>missing (eq ▸ edge),
        Finset.mem_erase.mpr ⟨fun eq=>noEdge (eq ▸ edge),subset r present⟩⟩
    have cap := Finset.card_le_card narrower
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨different,site⟩),
      Finset.card_erase_of_mem other,size,←physical r,full] at cap
    omega
  let x : Outside P := ⟨T.vertex 0,fun i=>noP i _⟩
  let y : Outside P := ⟨T.vertex 9,fun i=>noP i _⟩
  have different : x≠y := by
    intro same
    have eq : (0 : Fin 10)=9 := T.injective (congrArg Subtype.val same)
    exact (by decide : (0 : Fin 10)≠9) eq
  have finish {a b : Nat} (amount : a+b=4) (mark : Fin a→Fin 10)
      (markInj : Function.Injective mark)
      (insideLeft : ∀ r,G.Adj x.val (T.vertex (mark r)))
      (insideRight : ∀ r,G.Adj y.val (T.vertex (mark r)))
      (assign : Fin b ↪ C) : False := by
    let inner (i : Fin a) : Outside P := ⟨T.vertex (mark i),fun j=>noP j _⟩
    let ext (i : Fin b) : Outside P := (assign i).val.val
    let w : Fin (a+b)→Outside P := Fin.addCases (m:=a) (n:=b) (motive:=fun _=>Outside P) inner ext
    have inj : Function.Injective w := by
      intro i j same
      revert same
      refine Fin.addCases (m:=a) (n:=b) ?_ ?_ i
      · intro i
        refine Fin.addCases (m:=a) (n:=b) ?_ ?_ j
        · intro j eq
          have eq' : inner i=inner j := by simpa only [w,Fin.addCases_left] using eq
          exact congrArg (Fin.castAdd b) (markInj (T.injective (congrArg Subtype.val eq')))
        · intro j eq
          have eq' : inner i=ext j := by simpa only [w,Fin.addCases_left,Fin.addCases_right] using eq
          exact ((assign j).val.property (mark i) eq').elim
      · intro i
        refine Fin.addCases (m:=a) (n:=b) ?_ ?_ j
        · intro j eq
          have eq' : inner j=ext i := by simpa only [w,Fin.addCases_left,Fin.addCases_right] using eq.symm
          exact ((assign i).val.property (mark j) eq').elim
        · intro j eq
          have eq' : ext i=ext j := by simpa only [w,Fin.addCases_right] using eq
          exact congrArg (Fin.natAdd a) (assign.injective (Subtype.ext (Subtype.ext eq')))
    have firstEdges (r : Fin (a+b)) : G.Adj x.val (w r).val := by
      refine Fin.addCases (m:=a) (n:=b) ?_ ?_ r
      · intro i
        simpa only [w,Fin.addCases_left] using insideLeft i
      · intro i
        rw [show w (Fin.natAdd a i)=ext i by simp only [w,Fin.addCases_right]]
        change row 0 (assign i).val
        exact edgeAt (Finset.mem_inter.mp (assign i).property).1
    have lastEdges (r : Fin (a+b)) : G.Adj y.val (w r).val := by
      refine Fin.addCases (m:=a) (n:=b) ?_ ?_ r
      · intro i
        simpa only [w,Fin.addCases_left] using insideRight i
      · intro i
        rw [show w (Fin.natAdd a i)=ext i by simp only [w,Fin.addCases_right]]
        change row 3 (assign i).val
        exact edgeAt (Finset.mem_inter.mp (assign i).property).2
    let finish : Fin 4→Outside P := w ∘ Fin.cast amount.symm
    obtain ⟨R,start,finishR,support⟩ := OddTriangleEndpointFourFan8.short_four G minimumDegree
      margin triangleFree P absent x y different finish (inj.comp (Fin.cast_injective _))
      (fun i=>firstEdges _) (fun i=>lastEdges _)
    exact minimal 4 (by omega) ⟨by omega,R,start.trans first,finishR.trans last,fun j i=>support i j⟩
  by_cases fullFirst : CQ 0=2
  · by_cases fullLast : CQ 3=2
    · let mark (i : Fin 2) : Fin 10 := if i=0 then 1 else 8
      apply finish (a:=2) (b:=2) (by decide) mark (by decide +kernel) _ _ assign
      · intro i
        fin_cases i
        · exact hit 0 fullFirst 1 9 (by decide) (by decide) (by decide) noChord (by decide)
        exact hit 0 fullFirst 8 9 (by decide) (by decide) (by decide) noChord (by decide)
      intro i
      fin_cases i
      · exact hit 3 fullLast 1 0 (by decide) (by decide) (by decide) (fun e=>noChord e.symm) (by decide)
      exact hit 3 fullLast 8 0 (by decide) (by decide) (by decide) (fun e=>noChord e.symm) (by decide)
    have three : 3≤(S 0∩S 3).card := by omega
    obtain ⟨assign3⟩ : Nonempty (Fin 3 ↪ C) :=
      Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,cardC] using three)
    apply finish (a:=1) (b:=3) (by decide) (fun _=>8) (by decide) _ _ assign3
    · intro i
      exact hit 0 fullFirst 8 9 (by decide) (by decide) (by decide) noChord (by decide)
    intro i
    exact (T.step (8 : Fin 9)).symm
  have fullLast : CQ 3=2 := by omega
  have three : 3≤(S 0∩S 3).card := by omega
  obtain ⟨assign3⟩ : Nonempty (Fin 3 ↪ C) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,cardC] using three)
  apply finish (a:=1) (b:=3) (by decide) (fun _=>1) (by decide) _ _ assign3
  · intro i
    exact T.step (0 : Fin 9)
  intro i
  exact hit 3 fullLast 1 0 (by decide) (by decide) (by decide) (fun e=>noChord e.symm) (by decide)

#print axioms shorten_eight

end Erdos556External.OddTriangleShortenEight8
