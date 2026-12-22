module
public meta import Lean.PrivateName
import all Erdos556External.ShortOutsideEight
import all Odd29ShortenNine9
import all Erdos556External.BicycleLengthBound
import all Erdos556External.Even47DetourIncidence
import Lean

/-! Christian Hissibini, private. The short-path reduction at surplus nine. -/

namespace Erdos556External.Odd29OrdinaryShortenEight9Stock45
open SimpleGraph Erdos556.OddWindows PathExtension
open PathDoubleSweep (contacts)
open TwoPathExtension
open ThreeSegmentFan (Exterior)
open scoped Classical
universe u
set_option autoImplicit false

macro "odd73OrdinaryEightFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortOutsideEight name.getId))

private abbrev Band := (odd73OrdinaryEightFact% Erdos556External.ShortOutsideEight.Band)

theorem shorten_eight {V:Type u} [Fintype V] {p q δ:Nat} (G:SimpleGraph V)
    (minimumDegree:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+9 ≤ 4*δ) (stock : 45≤δ) (roof : p≤56)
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
    obtain ⟨r,lo,hi,R,start,finish,support⟩:=Odd29ShortenNine9.shorten_nine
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
  let contactGrid := {ij:Fin (p+1)×Fin 10//G.Adj (P.vertex ij.1) (T.vertex ij.2)}
  have totalContacts : CombSweep.contactCount P T ≤ p+10 := by
    by_contra dense
    obtain ⟨R,start,finish,_⟩:=CombSweep.extend_two (fun {_ _} e=>e.symm) P T noP (by omega)
    exact noTwo ⟨R,start,finish⟩
  have spare (j : Fin 10) (new : ∀ r,j≠pick r) :
      (∑ r : Fin 4,CP r)+contacts P (T.vertex j)≤p+10 := by
    let D := Σ r : Fin 4,{i : Fin (p+1) // G.Adj (T.vertex (pick r)) (P.vertex i)}
    let J := {i : Fin (p+1) // G.Adj (T.vertex j) (P.vertex i)}
    let map : D⊕J→contactGrid := Sum.elim
      (fun a=>⟨(a.2.val,pick a.1),a.2.property.symm⟩)
      (fun a=>⟨(a.val,j),a.property.symm⟩)
    have inj : Function.Injective map := by
      rintro (⟨a,h⟩|h) (⟨b,t⟩|t) same
      · have eq : a=b := pickInj (congrArg Prod.snd (congrArg Subtype.val same))
        subst b
        exact congrArg Sum.inl (congrArg (Sigma.mk a) (Subtype.ext (congrArg Prod.fst (congrArg Subtype.val same))))
      · exact (new a (congrArg Prod.snd (congrArg Subtype.val same)).symm).elim
      · exact (new b (congrArg Prod.snd (congrArg Subtype.val same))).elim
      exact congrArg Sum.inr (Subtype.ext (congrArg Prod.fst (congrArg Subtype.val same)))
    have counted := Fintype.card_le_of_injective map inj
    have mass : (∑ r : Fin 4,CP r)+contacts P (T.vertex j)≤CombSweep.contactCount P T := by
      simpa only [Fintype.card_sum,Fintype.card_sigma,D,J,contactGrid,CP,contacts,CombSweep.contactCount] using counted
    exact mass.trans totalContacts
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
    exact actual.trans totalContacts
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
  have noThree (i j : Fin 10) (far : i.val+3<j.val) (a b : Z) (ab : G.Adj a.val.val b.val.val)
      (enter : G.Adj (T.vertex i) a.val.val) (leave : G.Adj b.val.val (T.vertex j)) : False := by
    have ends : T.vertex i≠T.vertex j := fun equal=>by
      have val := congrArg Fin.val (T.injective equal)
      omega
    have freshA (k : Fin 10) : T.vertex k≠a.val.val :=
      fun equal=>a.property k (Subtype.ext equal)
    have freshB (k : Fin 10) : T.vertex k≠b.val.val :=
      fun equal=>b.property k (Subtype.ext equal)
    let R : Path G.Adj 4 := Erdos556.IndexedPaths.ofList [T.vertex i,a.val.val,b.val.val,T.vertex j]
      ⟨by simp [List.nodup_cons,ends,freshA,freshB,G.ne_of_adj ab,
          fun k=>(freshA k).symm,fun k=>(freshB k).symm],
        .cons enter (.cons ab (.cons leave (.single _)))⟩ rfl
    have interior (t : Fin 4) (positive : 0<t.val) (bound : t.val<3) :
        (∀ k,T.vertex k≠R.vertex t) ∧ (∀ k,P.vertex k≠R.vertex t) := by
      have positions : t=1 ∨ t=2 := by omega
      rcases positions with rfl|rfl
      · exact ⟨freshA,a.val.property⟩
      exact ⟨freshB,b.val.property⟩
    obtain ⟨U,starts,ends,support⟩ := PathSegmentSplice.replace_segment T R (by decide) i j
      (by omega) rfl rfl (fun t lo hi=>(interior t lo hi).1)
    apply minimal (9-j.val+i.val+3) (by omega)
    refine ⟨by omega,U,starts.trans first,ends.trans last,?_⟩
    intro t k
    rcases support t with ⟨s,equal⟩|⟨s,positive,bound,equal⟩
    · rw [equal]
      exact noP k s
    rw [equal]
    exact (interior s positive bound).2 k
  let U := (((S 0∪S 1)∪S 2)∪S 3)
  let I := S 0∩S 3
  have outsideUnion (w : ↥I) (z : Z) (wz : G.Adj w.val.val.val z.val.val) : z∉U := by
    have wFirst := edgeAt (Finset.mem_inter.mp w.property).1
    have wLast := edgeAt (Finset.mem_inter.mp w.property).2
    intro present
    simp only [U,Finset.mem_union] at present
    rcases present with ((present|present)|present)|present
    · exact noThree 0 9 (by decide) z w.val wz.symm (edgeAt present) wLast.symm
    · exact noThree 3 9 (by decide) z w.val wz.symm (edgeAt present) wLast.symm
    · exact noThree 0 6 (by decide) w.val z wz wFirst (edgeAt present).symm
    exact noThree 0 9 (by decide) w.val z wz wFirst (edgeAt present).symm
  have cannot (R : Path G.Adj 5) (start : R.vertex 0=T.vertex 0) (finish : R.vertex 4=T.vertex 9)
      (fresh : ∀ i j,P.vertex i≠R.vertex j) : False :=
    minimal 4 (by omega) ⟨by decide,R,start.trans first,finish.trans last,fun j i=>fresh i j⟩
  have uniqueNeighbor (a b : ↥I) (different : a≠b) (z : Z)
      (az : G.Adj a.val.val.val z.val.val) (bz : G.Adj b.val.val.val z.val.val) : False := by
    have firstA := edgeAt (Finset.mem_inter.mp a.property).1
    have lastB := edgeAt (Finset.mem_inter.mp b.property).2
    have neq : a.val.val.val≠b.val.val.val := fun eq=>different (Subtype.ext (Subtype.ext (Subtype.ext eq)))
    have zNeA := G.ne_of_adj az
    have zNeB := G.ne_of_adj bz
    have sep : T.vertex (0 : Fin 10)≠T.vertex 9 :=
      fun eq=>(by decide : (0 : Fin 10)≠9) (T.injective eq)
    have off (w : Z) (k : Fin 10) : T.vertex k≠w.val.val := fun eq=>w.property k (Subtype.ext eq)
    let route := [T.vertex 0,a.val.val.val,z.val.val,b.val.val.val,T.vertex 9]
    have once : route.Nodup := by
      simp [route,List.nodup_cons,neq,zNeA,zNeB.symm,sep,off,fun w k=>(off w k).symm]
    have walk : Erdos556Splices.Chain G.Adj route :=
      .cons firstA (.cons az (.cons bz.symm (.cons lastB.symm (.single _))))
    let R : Path G.Adj 5 := Erdos556.IndexedPaths.ofList route ⟨once,walk⟩ rfl
    apply cannot R rfl rfl
    intro i j
    fin_cases j
    · exact noP i 0
    · exact a.val.val.property i
    · exact z.val.property i
    · exact b.val.val.property i
    exact noP i 9
  let AdjOut (w : ↥I) := {z : Z // G.Adj w.val.val.val z.val.val}
  have many (w : ↥I) : 2≤Fintype.card (AdjOut w) := by
    have sparse := BicycleLengthBound.contacts_sparse G P absent w.val.val.val w.val.val.property
    have core : contacts T w.val.val.val≤10 :=
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin _)
    have degree := minimumDegree w.val.val.val
    rw [ShortWindowDetours.two_path_degree_split G P T noP w.val.val,
      Even47DetourIncidence.exterior_rows G P T noP (fun _=>w.val.val) 0] at degree
    change δ≤contacts P w.val.val.val+contacts T w.val.val.val+Fintype.card (AdjOut w) at degree
    omega
  let complement := (Finset.univ : Finset Z)\U
  let map : (Σ w:↥I, AdjOut w) → ↥complement :=
    fun a=>⟨a.2.val,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outsideUnion a.1 a.2.val a.2.property⟩⟩
  have inj : Function.Injective map := by
    rintro ⟨a,x⟩ ⟨b,y⟩ same
    have eq : x.val=y.val := congrArg Subtype.val same
    have share : a=b := by
      by_contra different
      exact uniqueNeighbor a b different x.val x.property (eq ▸ y.property)
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext eq)
  have bill := Fintype.card_le_of_injective map inj
  have paid : 2*I.card≤complement.card := by
    rw [Fintype.card_sigma, Fintype.card_coe] at bill
    have lower := Finset.sum_le_sum (s:=(Finset.univ : Finset ↥I)) (fun w _=>many w)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,Nat.nsmul_eq_mul,Nat.mul_comm 2]
      using lower.trans bill
  have totalComplement : complement.card+U.card=Fintype.card Z := by
    have eq : complement∪U=(Finset.univ : Finset Z) := Finset.sdiff_union_of_subset (Finset.subset_univ _)
    have separate : Disjoint complement U :=
      Finset.disjoint_left.mpr (fun _ mem inside=>(Finset.mem_sdiff.mp mem).2 inside)
    rw [←Finset.card_union_of_disjoint separate,eq,Finset.card_univ]
  rw [c01,c02,c12,c13,c23,add_zero,add_zero,add_zero,add_zero,add_zero] at count
  change CZ 0+CZ 1+CZ 2+CZ 3≤U.card+I.card at count
  have noCommon : I.card=0 := by omega
  have fullUnion : U=(Finset.univ : Finset Z) := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ]
    omega
  have capQ0 : CQ 0=3 := by omega
  have capQ9 : CQ 3=3 := by omega
  have full3 : δ=CP 1+2+(S 1).card := by rw [←counted];omega
  have full6 : δ=CP 2+2+(S 2).card := by rw [←counted];omega
  have endpointHit (a : Fin 4) (j : Fin 10) (specific : a=0 ∧ j=8 ∨ a=3 ∧ j=1)
      (cap : CQ a=3) : G.Adj (T.vertex (pick a)) (T.vertex j) := by
    by_contra absent
    have room : neighbors a⊆(allowedBand a).erase j := by
      intro v member
      refine Finset.mem_erase.mpr ⟨fun equal=>absent (equal ▸ (Finset.mem_filter.mp member).2),subset a member⟩
    have cap' : ((allowedBand a).erase j).card≤2 := by
      rcases specific with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
    have combined := (physical a).trans_le ((Finset.card_le_card room).trans cap')
    omega
  have chord09 := endpointHit 0 8 (Or.inl ⟨rfl,rfl⟩) capQ0
  have chord91 := endpointHit 3 1 (Or.inr ⟨rfl,rfl⟩) capQ9
  have sparse0 := BicycleLengthBound.contacts_sparse G P absent (T.vertex (pick 0)) (fun i=>noP i _)
  have sparse9 := BicycleLengthBound.contacts_sparse G P absent (T.vertex (pick 3)) (fun i=>noP i _)
  change 2*CP 0≤p+2 at sparse0
  change 2*CP 3≤p+2 at sparse9
  have active : 0<CP 1 ∨ 0<CP 2 := by omega
  have noTwoShort (i j : Fin 10) (far : i.val+2<j.val) (near : j.val ≤ i.val+8) (w : Z)
      (firstEdge : G.Adj (T.vertex i) w.val.val) (lastEdge : G.Adj (T.vertex j) w.val.val) : False := by
    have offT (k : Fin 10) : T.vertex k≠w.val.val := fun eq=>w.property k (Subtype.ext eq)
    obtain ⟨r,_,lo,sh,R,start,finish,support⟩ := PathSegmentSplice.fresh_shortcut T i j
      (by omega) (by omega) w.val.val offT firstEdge lastEdge.symm
    apply minimal r sh
    refine ⟨lo,R,start.trans first,finish.trans last,?_⟩
    intro a b
    rcases support a with ⟨j,eq⟩|eq
    · rw [eq];exact noP b j
    rw [eq];exact w.val.property b
  have thin (j : Fin 10) (position : j=2 ∨ j=7) : contacts T (T.vertex j)≤2 := by
    let near := Finset.univ.filter (fun i : Fin 10=>Band j.val i.val ∧ Band i.val j.val)
    let actual := Finset.univ.filter (fun i : Fin 10=>G.Adj (T.vertex j) (T.vertex i))
    have compare : actual⊆near := by
      intro i hi
      have edge := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (odd73OrdinaryEightFact% Erdos556External.ShortOutsideEight.neighbor_band)
          G T first last inside minimal j i edge,
        (odd73OrdinaryEightFact% Erdos556External.ShortOutsideEight.neighbor_band)
          G T first last inside minimal i j edge.symm⟩
    have equal : contacts T (T.vertex j)=actual.card :=
      (fanFact% Erdos556External.TwoPathExtension.filter_card) _
    have bound : near.card≤2 := by rcases position with rfl|rfl <;> decide +kernel
    exact equal.trans_le ((Finset.card_le_card compare).trans bound)
  have large (j : Fin 10) (position : j=2 ∨ j=7) :
      δ-2≤(Finset.univ.filter (fun z : Z=>G.Adj (T.vertex j) z.val.val)).card := by
    have noTag : ∀ r,j≠pick r := by
      intro r same
      have h := congrArg Fin.val same
      rcases position with rfl|rfl
      · change 2=3*r.val at h
        omega
      · change 7=3*r.val at h
        omega
    have boundP := spare j noTag
    rw [(odd73OrdinaryEightFact% Erdos556External.ShortOutsideEight.sum_four)] at boundP
    have zero : contacts P (T.vertex j)=0 := by omega
    let w : Outside P := ⟨T.vertex j,fun i=>noP i j⟩
    have minW := minimumDegree (T.vertex j)
    rw [ShortWindowDetours.two_path_degree_split G P T noP w,
      Even47DetourIncidence.exterior_rows G P T noP (fun _=>w) 0] at minW
    change δ≤contacts P (T.vertex j)+contacts T (T.vertex j)+Fintype.card {z : Z // G.Adj (T.vertex j) z.val.val} at minW
    have eq : Fintype.card {z : Z // G.Adj (T.vertex j) z.val.val}=
        (Finset.univ.filter (fun z : Z=>G.Adj (T.vertex j) z.val.val)).card :=
      (fanFact% Erdos556External.TwoPathExtension.filter_card) _
    rw [zero,eq] at minW
    have bound := thin j position
    omega
  have offT (w : Z) (j : Fin 10) : T.vertex j≠w.val.val := fun eq=>w.property j (Subtype.ext eq)
  have differentT {a b : Fin 10} (sep : a≠b) : T.vertex a≠T.vertex b := fun eq=>sep (T.injective eq)
  rcases active with leftActive|rightActive
  · let N := Finset.univ.filter (fun z : Z=>G.Adj (T.vertex 2) z.val.val)
    have found : ∃ z∈N,z∈S 0 := by
      by_contra! absent
      have sub : N⊆S 1 := by
        intro z hz
        have inU : z∈U := by rw [fullUnion];simp
        have edge := (Finset.mem_filter.mp hz).2
        simp only [U,Finset.mem_union] at inU
        rcases inU with ((q|q)|q)|q
        · exact (absent z hz q).elim
        · exact q
        · exact (noTwoShort 2 6 (by decide) (by decide) z edge (edgeAt q)).elim
        exact (noTwoShort 2 9 (by decide) (by decide) z edge (edgeAt q)).elim
      have cost := (large 2 (Or.inl rfl)).trans (Finset.card_le_card sub)
      omega
    obtain ⟨z,inN,inS⟩ := found
    let route := [T.vertex 0,z.val.val,T.vertex 2,T.vertex 1,T.vertex 9]
    have once : route.Nodup := by
      simp [route,List.nodup_cons,offT,fun w j=>(offT w j).symm,differentT]
    have walk : Erdos556Splices.Chain G.Adj route :=
      .cons (edgeAt inS) (.cons (Finset.mem_filter.mp inN).2.symm
        (.cons (T.step 1).symm (.cons chord91.symm (.single _))))
    let R : Path G.Adj 5 := Erdos556.IndexedPaths.ofList route ⟨once,walk⟩ rfl
    apply cannot R rfl rfl
    intro i j
    fin_cases j
    · exact noP i 0
    · exact z.val.property i
    · exact noP i 2
    · exact noP i 1
    exact noP i 9
  let N := Finset.univ.filter (fun z : Z=>G.Adj (T.vertex 7) z.val.val)
  have found : ∃ z∈N,z∈S 3 := by
    by_contra! absent
    have sub : N⊆S 2 := by
      intro z hz
      have inU : z∈U := by rw [fullUnion];simp
      have edge := (Finset.mem_filter.mp hz).2
      simp only [U,Finset.mem_union] at inU
      rcases inU with ((q|q)|q)|q
      · exact (noTwoShort 0 7 (by decide) (by decide) z (edgeAt q) edge).elim
      · exact (noTwoShort 3 7 (by decide) (by decide) z (edgeAt q) edge).elim
      · exact q
      exact (absent z hz q).elim
    have cost := (large 7 (Or.inr rfl)).trans (Finset.card_le_card sub)
    omega
  obtain ⟨z,inN,inS⟩ := found
  let route := [T.vertex 0,T.vertex 8,T.vertex 7,z.val.val,T.vertex 9]
  have once : route.Nodup := by
    simp [route,List.nodup_cons,offT,fun w j=>(offT w j).symm,differentT]
  have walk : Erdos556Splices.Chain G.Adj route :=
    .cons chord09 (.cons (T.step 7).symm (.cons (Finset.mem_filter.mp inN).2 (.cons (edgeAt inS).symm (.single _))))
  let R : Path G.Adj 5 := Erdos556.IndexedPaths.ofList route ⟨once,walk⟩ rfl
  apply cannot R rfl rfl
  intro i j
  fin_cases j
  · exact noP i 0
  · exact noP i 8
  · exact noP i 7
  · exact z.val.property i
  exact noP i 9

#print axioms shorten_eight

end Erdos556External.Odd29OrdinaryShortenEight9Stock45
