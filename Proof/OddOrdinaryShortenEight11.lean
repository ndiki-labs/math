module
public meta import Lean.PrivateName
import all Erdos556External.ShortOutsideEight
import all Odd73ShortenNine
import all Odd33EndpointFourFan11
import Lean

/-! Christian Hissibini, private. The short-path reduction at surplus 11. -/

namespace Erdos556External.OddOrdinaryShortenEight11
open SimpleGraph Erdos556.OddWindows PathExtension
open PathDoubleSweep (contacts)
open TwoPathExtension (Outside outsideEdge liftOutside outsideContacts)
open ThreeSegmentFan (Exterior)
open scoped Classical
universe u
set_option autoImplicit false

macro "odd73OrdinaryEightFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortOutsideEight name.getId))

private abbrev Band := (odd73OrdinaryEightFact% Erdos556External.ShortOutsideEight.Band)

theorem shorten_eight {V:Type u} [Fintype V] {p q δ:Nat} (G:SimpleGraph V)
    (minimumDegree:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+11 ≤ 4*δ)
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
    obtain ⟨r,lo,hi,R,start,finish,support⟩:=Odd73ShortenNine.shorten_nine
      (fun {_ _} e=>e.symm) (fun _ e=>G.irrefl e) minimumDegree (by omega) P T lower noP noTwo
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
      (odd73OrdinaryEightFact% Erdos556External.ShortOutsideEight.neighbor_band)
        G T first last inside minimal (pick r) j edge,
      (odd73OrdinaryEightFact% Erdos556External.ShortOutsideEight.neighbor_band)
        G T first last inside minimal j (pick r) edge.symm⟩
  have physical (r : Fin 4) : CQ r=(neighbors r).card :=
    (fanFact% Erdos556External.TwoPathExtension.filter_card) _
  have qEach (r : Fin 4) : CQ r≤(if r=0 ∨ r=3 then 3 else 2) := by
    have finiteIndices : ∀ r : Fin 4, (allowedBand r).card≤(if r=0 ∨ r=3 then 3 else 2) := by decide +kernel
    exact (physical r).trans_le ((Finset.card_le_card (subset r)).trans (finiteIndices r))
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
  have exclude_four (x y : Outside P) (xEq : x.val=T.vertex 0) (yEq : y.val=T.vertex 9)
      (different : x≠y) (w : Fin 4→Outside P) (once : Function.Injective w)
      (firstEdges : ∀ r,G.Adj x.val (w r).val) (lastEdges : ∀ r,G.Adj y.val (w r).val) : False := by
    have independent (i j : Fin 4) : ¬G.Adj (w i).val (w j).val := by
      intro edge
      have xy : x.val≠y.val := fun eq=>different (Subtype.ext eq)
      have iNe : (w i).val≠(w j).val := fun eq=>G.irrefl (eq ▸ edge)
      have xFresh (r : Fin 4) : x.val≠(w r).val := fun eq=>G.irrefl (eq ▸ firstEdges r)
      have yFresh (r : Fin 4) : y.val≠(w r).val := fun eq=>G.irrefl (eq ▸ lastEdges r)
      let path := [x.val,(w i).val,(w j).val,y.val]
      have oncePath : path.Nodup := by
        simp [path,List.nodup_cons,xy,iNe,xFresh,fun r=>(yFresh r).symm]
      have chain : Erdos556Splices.Chain G.Adj path :=
        .cons (firstEdges i) (.cons edge (.cons (lastEdges j).symm (.single _)))
      let R : Path G.Adj 4 := Erdos556.IndexedPaths.ofList path ⟨oncePath,chain⟩ rfl
      apply minimal 3 (by omega)
      refine ⟨by omega,R,xEq.trans first,yEq.trans last,?_⟩
      intro a b
      have present : R.vertex a∈path := List.getElem_mem _
      simp only [path,List.mem_cons,List.not_mem_nil,or_false] at present
      rcases present with hit|hit|hit|hit
      · rw [hit];exact x.property b
      · rw [hit];exact (w i).property b
      · rw [hit];exact (w j).property b
      rw [hit]
      exact y.property b
    obtain ⟨R,start,finish,support⟩ := Odd33EndpointFourFan11.short_four G minimumDegree margin P absent
      x y different w once independent firstEdges lastEdges
    exact minimal 4 (by omega) ⟨by omega,R,start.trans (xEq.trans first),finish.trans (yEq.trans last),
      fun j i=>support i j⟩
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
    exact exclude_four x y rfl rfl different w injective firstEdges lastEdges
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
  have q0:=qEach 0
  have q1:=qEach 1
  have q2:=qEach 2
  have q3:=qEach 3
  rw [(odd73OrdinaryEightFact% Erdos556External.ShortOutsideEight.sum_four)] at pBound
  rw [←counted 0,←counted 1,←counted 2,←counted 3] at count
  simp at q0 q1 q2 q3
  have hit (r : Fin 4) (full : CQ r=3) (j : Fin 10) (site : j∈allowedBand r)
      (size : (allowedBand r).card=3) : G.Adj (T.vertex (pick r)) (T.vertex j) := by
    by_contra missing
    have narrower : neighbors r⊆(allowedBand r).erase j := by
      intro l present
      have edge := (Finset.mem_filter.mp present).2
      exact Finset.mem_erase.mpr ⟨fun eq=>missing (eq ▸ edge),subset r present⟩
    have cap := Finset.card_le_card narrower
    rw [Finset.card_erase_of_mem site,size,←physical r,full] at cap
    omega
  have someInner (r : Fin 4) (enough : 2≤CQ r)
      (small : (((allowedBand r).erase 1).erase 8).card≤1) :
      G.Adj (T.vertex (pick r)) (T.vertex 1) ∨ G.Adj (T.vertex (pick r)) (T.vertex 8) := by
    by_contra! missing
    have narrower : neighbors r⊆((allowedBand r).erase 1).erase 8 := by
      intro j present
      have edge : G.Adj (T.vertex (pick r)) (T.vertex j) := (Finset.mem_filter.mp present).2
      exact Finset.mem_erase.mpr ⟨fun eq=>missing.2 (eq ▸ edge),Finset.mem_erase.mpr
        ⟨fun eq=>missing.1 (eq ▸ edge),subset r present⟩⟩
    have cap := (Finset.card_le_card narrower).trans small
    rw [←physical r] at cap
    omega
  by_cases three : 3≤(S 0∩S 3).card
  · have shared : ∃ j : Fin 10, G.Adj (T.vertex 0) (T.vertex j) ∧ G.Adj (T.vertex 9) (T.vertex j) := by
      by_cases left : CQ 0=3
      · rcases someInner 3 (by omega) (by decide) with e|e
        · exact ⟨1,hit 0 left 1 (by decide) (by decide),e⟩
        exact ⟨8,hit 0 left 8 (by decide) (by decide),e⟩
      have right : CQ 3=3 := by omega
      rcases someInner 0 (by omega) (by decide) with e|e
      · exact ⟨1,e,hit 3 right 1 (by decide) (by decide)⟩
      exact ⟨8,e,hit 3 right 8 (by decide) (by decide)⟩
    obtain ⟨j, enter, leave⟩ := shared
    let C := {z : Z // z∈S 0∩S 3}
    have size : Fintype.card C=(S 0∩S 3).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
    obtain ⟨e⟩ : Nonempty (Fin 3 ↪ C) :=
      Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,size] using three)
    let x : Outside P := ⟨T.vertex 0,fun i=>noP i _⟩
    let y : Outside P := ⟨T.vertex 9,fun i=>noP i _⟩
    have different : x≠y := fun same =>
      (by decide : (0 : Fin 10)≠9) (T.injective (congrArg Subtype.val same))
    let inner : Outside P := ⟨T.vertex j,fun i=>noP i _⟩
    let ext (r : Fin 3) : Outside P := (e r).val.val
    let w : Fin 4 → Outside P := Fin.cases inner ext
    have once : Function.Injective w := by
      intro a b same
      revert same
      refine Fin.cases ?_ (fun u => ?_) a <;> refine Fin.cases ?_ (fun v=>?_) b
      · exact fun _=>rfl
      · exact fun same=>((e v).val.property j same).elim
      · exact fun same=>((e u).val.property j same.symm).elim
      · exact fun same=>congrArg Fin.succ (e.injective (Subtype.ext (Subtype.ext same)))
    have firstEdges (r : Fin 4) : G.Adj x.val (w r).val := by
      refine Fin.cases enter (fun s => ?_) r
      exact edgeAt (Finset.mem_inter.mp (e s).property).1
    have lastEdges (r : Fin 4) : G.Adj y.val (w r).val := by
      refine Fin.cases leave (fun s => ?_) r
      exact edgeAt (Finset.mem_inter.mp (e s).property).2
    exact exclude_four x y rfl rfl different w once firstEdges lastEdges
  have fullFirst : CQ 0=3 := by omega
  have fullLast : CQ 3=3 := by omega
  have two : 2≤(S 0∩S 3).card := by omega
  let C := {z : Z // z∈S 0∩S 3}
  have cardC : Fintype.card C=(S 0∩S 3).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
  obtain ⟨assign⟩ : Nonempty (Fin 2 ↪ C) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,cardC] using two)
  let x : Outside P := ⟨T.vertex 0,fun i=>noP i _⟩
  let y : Outside P := ⟨T.vertex 9,fun i=>noP i _⟩
  have different : x≠y := by
    intro same
    have eq : (0 : Fin 10)=9 := T.injective (congrArg Subtype.val same)
    exact (by decide : (0 : Fin 10)≠9) eq
  let mark (a : Fin 2) : Fin 10 := if a=0 then 1 else 8
  have mark_inj : Function.Injective mark := by decide +kernel
  let inner (a : Fin 2) : Outside P := ⟨T.vertex (mark a),fun i=>noP i _⟩
  let ext (a : Fin 2) : Outside P := (assign a).val.val
  let w : Fin 4→Outside P := fun i=>Fin.addCases (m:=2) (n:=2) (motive:=fun _=>Outside P) inner ext i
  have inj : Function.Injective w := by
    intro i j same
    revert same
    refine Fin.addCases (m:=2) (n:=2) ?_ ?_ i
    · intro a
      refine Fin.addCases (m:=2) (n:=2) ?_ ?_ j
      · intro b eq
        have eq' : inner a=inner b := by simpa only [w,Fin.addCases_left] using eq
        exact congrArg (Fin.castAdd 2) (mark_inj (T.injective (congrArg Subtype.val eq')))
      · intro b eq
        have eq' : inner a=ext b := by simpa only [w,Fin.addCases_left,Fin.addCases_right] using eq
        exact ((assign b).val.property (mark a) eq').elim
    · intro a
      refine Fin.addCases (m:=2) (n:=2) ?_ ?_ j
      · intro b eq
        have eq' : inner b=ext a := by simpa only [w,Fin.addCases_left,Fin.addCases_right] using eq.symm
        exact ((assign a).val.property (mark b) eq').elim
      · intro b eq
        have eq' : ext a=ext b := by simpa only [w,Fin.addCases_right] using eq
        exact congrArg (Fin.natAdd 2) (assign.injective (Subtype.ext (Subtype.ext eq')))
  have firstEdges (r : Fin 4) : G.Adj x.val (w r).val := by
    refine Fin.addCases (m:=2) (n:=2) ?_ ?_ r
    · intro i
      simp only [w,Fin.addCases_left]
      fin_cases i
      · exact hit 0 fullFirst 1 (by decide) (by decide)
      exact hit 0 fullFirst 8 (by decide) (by decide)
    · intro i
      rw [show w (Fin.natAdd 2 i)=ext i by simp only [w,Fin.addCases_right]]
      change row 0 (assign i).val
      exact edgeAt (Finset.mem_inter.mp (assign i).property).1
  have lastEdges (r : Fin 4) : G.Adj y.val (w r).val := by
    refine Fin.addCases (m:=2) (n:=2) ?_ ?_ r
    · intro i
      simp only [w,Fin.addCases_left]
      fin_cases i
      · exact hit 3 fullLast 1 (by decide) (by decide)
      exact hit 3 fullLast 8 (by decide) (by decide)
    · intro i
      rw [show w (Fin.natAdd 2 i)=ext i by simp only [w,Fin.addCases_right]]
      change row 3 (assign i).val
      exact edgeAt (Finset.mem_inter.mp (assign i).property).2
  exact exclude_four x y rfl rfl different w inj firstEdges lastEdges

#print axioms shorten_eight

end Erdos556External.OddOrdinaryShortenEight11
