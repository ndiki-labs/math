module
public meta import Lean.PrivateName
import all C10ShortenNine
import all C18ShortenBook
namespace Erdos556External.C10ShortenEight
open SimpleGraph Erdos556.OddWindows PathExtension
open PathDoubleSweep (contacts)
open TwoPathExtension
open ThreeSegmentFan (Exterior)
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 1800000

macro "c10OrdinaryEightFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortOutsideEight name.getId))

private abbrev Band := (c10OrdinaryEightFact% Erdos556External.ShortOutsideEight.Band)

theorem shorten_with_reserve {V:Type u} [Fintype V] {p q δ:Nat} (G:SimpleGraph V)
    (minimumDegree:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin : Fintype.card V+1≤4*δ) (noTen : ∀ R : Path G.Adj 10,¬G.Adj (R.vertex 0) (R.vertex 9))
    (stock : 6≤δ) (pLong : 4≤p) (roof : p≤7)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (long:3 ≤ q)
    (apart:∀i j,P.vertex i≠Q.vertex j) (absent:¬Extends P) (stuck : ¬ShortExteriorSplice.ExtendsBy P (9-p))
    (a b : Fin (p+1)) (gap : a.val+4=b.val)
    (left : G.Adj (P.vertex a) (Q.vertex 0)) (right : G.Adj (Q.vertex (Fin.last q)) (P.vertex b)) :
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
    obtain ⟨r,lo,hi,R,start,finish,support⟩:=C10ShortenNine.shorten_nine
      (fun {_ _} e=>e.symm) (fun _ e=>G.irrefl e) noTen minimumDegree margin pLong (by omega) P T lower noP absent stuck
    exact minimal r (by omega) ⟨lo,R,start.trans first,finish.trans last,fun j i=>support i j⟩
  refine ⟨k,lower,?_,T,first,last,noP⟩
  by_contra tooLong
  have nine:k=9:=by omega
  subst k
  let pick:Fin 4 → Fin 10:=fun a=>⟨3*a.val,by have h:=a.isLt;omega⟩
  let CP:Fin 4 → Nat:=fun r=>contacts P (T.vertex (pick r))
  let CQ:Fin 4 → Nat:=fun r=>contacts T (T.vertex (pick r))
  let lifted:=liftOutside P T noP
  let Z:=Exterior P T noP
  let W:Fin 4 → Outside P:=fun r=>⟨T.vertex (pick r),fun i=>noP i _⟩
  let CZ:Fin 4 → Nat:=fun r=>outsideContacts lifted (W r)
  have pBound : (∑ r : Fin 4,CP r)≤p+3 :=
    C10Contact.selected G P T noP absent (by decide) pLong (by omega) stuck
  let neighbors (r : Fin 4) := Finset.univ.filter (fun j : Fin 10=>G.Adj (T.vertex (pick r)) (T.vertex j))
  let allowedBand (r : Fin 4) := Finset.univ.filter (fun j : Fin 10=>Band (3*r.val) j.val ∧ Band j.val (3*r.val) ∧
      ¬((3*r.val=0 ∧ j.val=9) ∨ (3*r.val=9 ∧ j.val=0)))
  have subset (r : Fin 4) : neighbors r⊆allowedBand r := by
    intro j member
    have edge : G.Adj (T.vertex (pick r)) (T.vertex j) := (Finset.mem_filter.mp member).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (c10OrdinaryEightFact% Erdos556External.ShortOutsideEight.neighbor_band)
        G T first last inside minimal (pick r) j edge,
      (c10OrdinaryEightFact% Erdos556External.ShortOutsideEight.neighbor_band)
        G T first last inside minimal j (pick r) edge.symm,?_⟩
    rintro (⟨pr,hj⟩|⟨pr,hj⟩)
    · have p0 : pick r=0 := Fin.ext pr
      have j9 : j=9 := Fin.ext hj
      rw [p0,j9] at edge
      exact noTen T edge
    · have p9 : pick r=9 := Fin.ext pr
      have j0 : j=0 := Fin.ext hj
      rw [p9,j0] at edge
      exact noTen T edge.symm
  have physical (r : Fin 4) : CQ r=(neighbors r).card :=
    (fanFact% Erdos556External.TwoPathExtension.filter_card) _
  have qEach (r : Fin 4) : CQ r≤2 := by
    have finiteIndices : ∀ r : Fin 4, (allowedBand r).card≤2 := by decide +kernel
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
  rw [(c10OrdinaryEightFact% Erdos556External.ShortOutsideEight.sum_four)] at pBound
  rw [←counted 0,←counted 1,←counted 2,←counted 3] at count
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
  let C := S 0∩S 3
  have wFirst (w : Z) (hw : w∈C) : G.Adj (T.vertex 0) w.val.val :=
    edgeAt (Finset.mem_inter.mp hw).1
  have wLast (w : Z) (hw : w∈C) : G.Adj (T.vertex 9) w.val.val :=
    edgeAt (Finset.mem_inter.mp hw).2
  have absentEverywhere (w z : Z) (hw : w∈C) (wz : G.Adj w.val.val z.val.val) (r : Fin 4) : z∉S r := by
    intro present
    have reach := edgeAt present
    have positions : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    rcases positions with rfl|rfl|rfl|rfl
    · exact noThree 0 9 (by decide) z w wz.symm reach (wLast w hw).symm
    · exact noThree 3 9 (by decide) z w wz.symm reach (wLast w hw).symm
    · exact noThree 0 6 (by decide) w z wz (wFirst w hw) reach.symm
    exact noThree 0 9 (by decide) w z wz (wFirst w hw) reach.symm
  have shortcut (u v : V) (start : G.Adj (T.vertex 0) u) (mid : G.Adj u v)
      (stop : G.Adj v (T.vertex 9)) (uLast : u≠T.vertex 9) (firstV : T.vertex 0≠v)
      (freshU : ∀ i,P.vertex i≠u) (freshV : ∀ i,P.vertex i≠v) : False := by
    let route := [T.vertex 0,u,v,T.vertex 9]
    have endsApart : T.vertex 0≠T.vertex 9 :=
      fun eq=>(by decide : (0 : Fin 10)≠9) (T.injective eq)
    have once : route.Nodup := by
      simp [route,List.nodup_cons,G.ne_of_adj start,G.ne_of_adj mid,G.ne_of_adj stop,
        endsApart,uLast,firstV]
    have chain : Erdos556Splices.Chain G.Adj route :=
      .cons start (.cons mid (.cons stop (.single _)))
    let R : Path G.Adj 4 := Erdos556.IndexedPaths.ofList route ⟨once,chain⟩ rfl
    apply minimal 3 (by omega)
    refine ⟨by omega,R,first,last,?_⟩
    intro t i
    have member : R.vertex t∈route := List.getElem_mem _
    simp only [route,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h
    · rw [h];exact noP i 0
    · rw [h];exact freshU i
    · rw [h];exact freshV i
    rw [h];exact noP i 9
  have noTwo (i j : Fin 10) (far : i.val+2<j.val) (extra : 3≤9-j.val+i.val+2)
      (w : Z) (enter : G.Adj (T.vertex i) w.val.val) (leave : G.Adj w.val.val (T.vertex j)) : False := by
    have ends : T.vertex i≠T.vertex j := fun equal=>by
      have val := congrArg Fin.val (T.injective equal)
      omega
    have fresh (k : Fin 10) : T.vertex k≠w.val.val :=
      fun equal=>w.property k (Subtype.ext equal)
    let R : Path G.Adj 3 := Erdos556.IndexedPaths.ofList [T.vertex i,w.val.val,T.vertex j]
      ⟨by simp [List.nodup_cons,ends,fresh,fun k=>(fresh k).symm],
        .cons enter (.cons leave (.single _))⟩ rfl
    have middle (k : Fin 3) (positive : 0<k.val) (inside : k.val<2) : k=1 := Fin.ext (by omega)
    obtain ⟨U,starts,ends,support⟩ := PathSegmentSplice.replace_segment T R (by decide) i j
      (by omega) rfl rfl (by intro k positive inside; rw [middle k positive inside];exact fresh)
    apply minimal (9-j.val+i.val+2) (by omega)
    refine ⟨extra,U,starts.trans first,ends.trans last,?_⟩
    intro t k
    rcases support t with ⟨j,equal⟩|⟨j,pos,inside,equal⟩
    · rw [equal]; exact noP k j
    rw [equal,middle j pos inside]
    exact w.val.property k
  have commonCore (w : Z) (hw : w∈C) : contacts T w.val.val≤2 := by
    let hitsAtCore : Finset (Fin 10) := Finset.univ.filter (fun j=>G.Adj w.val.val (T.vertex j))
    have countCore : contacts T w.val.val=hitsAtCore.card :=
      (fanFact% Erdos556External.TwoPathExtension.filter_card) _
    have noOne : ¬G.Adj w.val.val (T.vertex 1) := by
      intro edge
      exact shortcut (T.vertex 1) w.val.val (T.step 0) edge.symm (wLast w hw).symm
        (fun eq=>(by decide : (1 : Fin 10)≠9) (T.injective eq))
        (fun eq=>w.property 0 (Subtype.ext eq)) (fun i=>noP i 1) w.val.property
    have noEight : ¬G.Adj w.val.val (T.vertex 8) := by
      intro edge
      exact shortcut w.val.val (T.vertex 8) (wFirst w hw) edge (T.step 8)
        (fun eq=>w.property 9 (Subtype.ext eq.symm))
        (fun eq=>(by decide : (0 : Fin 10)≠8) (T.injective eq)) w.val.property (fun i=>noP i 8)
    have sub : hitsAtCore⊆({0,9} : Finset (Fin 10)) := by
      intro i inside
      have hit := (Finset.mem_filter.mp inside).2
      by_cases zero : i=0
      · simp [zero]
      by_cases last : i=9
      · simp [last]
      by_cases one : i=1
      · exact (noOne (one ▸ hit)).elim
      by_cases eight : i=8
      · exact (noEight (eight ▸ hit)).elim
      have valZero : i.val≠0 := fun h=>zero (Fin.ext h)
      have valOne : i.val≠1 := fun h=>one (Fin.ext h)
      have valEight : i.val≠8 := fun h=>eight (Fin.ext h)
      have valLast : i.val≠9 := fun h=>last (Fin.ext h)
      have bound := i.isLt
      by_cases low : i.val=2
      · exact (noTwo i 9 (by omega) (by omega) w hit.symm (wLast w hw).symm).elim
      exact (noTwo 0 i (by omega) (by omega) w (wFirst w hw) hit).elim
    rw [countCore]
    exact (Finset.card_le_card sub).trans (show ({0,9} : Finset (Fin 10)).card≤2 from by decide)
  have chooseNeighbor (w : Z) (hw : w∈C) : ∃ z : Z,G.Adj w.val.val z.val.val := by
    by_contra! empty
    have cross (i j : Fin (p+1)) (u v : V)
        (iu : G.Adj (P.vertex i) u) (uv : G.Adj u v) (vj : G.Adj v (P.vertex j))
        (hu : ∀ t,P.vertex t≠u) (hv : ∀ t,P.vertex t≠v) :
        i.val<j.val → i.val+3≤j.val := by
      intro h
      by_contra tooClose
      let D : Path G.Adj 2 := Erdos556.IndexedPaths.ofList [u,v]
        ⟨by simp [G.ne_of_adj uv],.cons uv (.single _)⟩ rfl
      have dis (t : Fin (p+1)) (r : Fin 2) : P.vertex t≠D.vertex r := by
        rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
        · exact hu t
        exact hv t
      exact stuck (C16Splice.insert (r:=1) G P D dis i j h (by omega) (by omega) iu vj)
    have ta : G.Adj (P.vertex a) (T.vertex 0) := by rw [show T.vertex 0=Q.vertex 0 from first];exact left
    have tb : G.Adj (P.vertex b) (T.vertex 9) := by
      rw [show T.vertex 9=Q.vertex (Fin.last q) from last];exact right.symm
    let H := {x : Fin (p+1) // G.Adj w.val.val (P.vertex x)}
    have pos (x : H) : x.val=a ∨ x.val=b ∨ x.val.val+3≤a.val ∨ b.val+3≤x.val.val := by
      have c1 := cross a x.val _ _ ta (wFirst w hw) x.property (fun t=>noP t 0) w.val.property
      have c2 := cross x.val a _ _ x.property.symm (wFirst w hw).symm ta.symm w.val.property (fun t=>noP t 0)
      have c3 := cross b x.val _ _ tb (wLast w hw) x.property (fun t=>noP t 9) w.val.property
      have c4 := cross x.val b _ _ x.property.symm (wLast w hw).symm tb.symm w.val.property (fun t=>noP t 9)
      omega
    let encode (x : H) : Fin 3 := if x.val=a then 0 else if x.val=b then 1 else 2
    have inj : Function.Injective encode := by
      intro x y same
      have hx := pos x
      have hy := pos y
      apply Subtype.ext
      dsimp only [encode] at same
      split_ifs at same <;> omega
    have sparse : contacts P w.val.val≤3 := by
      change Fintype.card H≤3
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective encode inj
    have core := commonCore w hw
    have degree := minimumDegree w.val.val
    rw [ShortWindowDetours.two_path_degree_split G P T noP w.val,
      Even47DetourIncidence.exterior_rows G P T noP (fun _=>w.val) 0] at degree
    change δ≤contacts P w.val.val+contacts T w.val.val+
      Fintype.card {z : Z // G.Adj w.val.val z.val.val} at degree
    have zero : Fintype.card {z : Z // G.Adj w.val.val z.val.val}=0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun z=>empty z.val z.property⟩
    omega
  have shared (w v z : Z) (hw : w∈C) (hv : v∈C) (different : w≠v)
      (wz : G.Adj w.val.val z.val.val) (vz : G.Adj v.val.val z.val.val) : False := by
    have sep (u : Z) (i : Fin 10) : T.vertex i≠u.val.val :=
      fun eq=>u.property i (Subtype.ext eq)
    have dv : w.val.val≠v.val.val := fun eq=>different (Subtype.ext (Subtype.ext eq))
    have ab : T.vertex 0≠T.vertex 9 :=
      fun eq=>(by decide : (0 : Fin 10)≠9) (T.injective eq)
    let path := [T.vertex 0,w.val.val,z.val.val,v.val.val,T.vertex 9]
    have once : path.Nodup := by
      simp [path,List.nodup_cons,sep,ab,dv,G.ne_of_adj wz,G.ne_of_adj vz.symm,
        fun (u : Z) (i : Fin 10)=>Ne.symm (sep u i)]
    have chain : Erdos556Splices.Chain G.Adj path :=
      .cons (wFirst w hw) (.cons wz (.cons vz.symm (.cons (wLast v hv).symm (.single _))))
    let R : Path G.Adj 5 := Erdos556.IndexedPaths.ofList path ⟨once,chain⟩ rfl
    apply minimal 4 (by omega)
    refine ⟨by omega,R,first,last,?_⟩
    intro t i
    have member : R.vertex t∈path := List.getElem_mem _
    simp only [path,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h
    · rw [h];exact noP i 0
    · rw [h];exact w.val.property i
    · rw [h];exact z.val.property i
    · rw [h];exact v.val.property i
    rw [h];exact noP i 9
  let U := ((S 0∪S 1)∪S 2)∪S 3
  let F := (Finset.univ : Finset Z) \ U
  let choose (w : {z : Z // z∈C}) : {z : Z // z∈F} := by
    let z := Classical.choose (chooseNeighbor w.val w.property)
    refine ⟨z,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩⟩
    intro mem
    have wz := Classical.choose_spec (chooseNeighbor w.val w.property)
    change z∈((S 0∪S 1)∪S 2)∪S 3 at mem
    simp only [Finset.mem_union] at mem
    rcases mem with ((a|b)|c)|d
    · exact absentEverywhere w.val z w.property wz 0 a
    · exact absentEverywhere w.val z w.property wz 1 b
    · exact absentEverywhere w.val z w.property wz 2 c
    exact absentEverywhere w.val z w.property wz 3 d
  have once : Function.Injective choose := by
    intro w v same
    apply Subtype.ext
    by_contra different
    have hit := congrArg Subtype.val same
    have firstLink : G.Adj w.val.val.val (choose w).val.val.val :=
      Classical.choose_spec (chooseNeighbor w.val w.property)
    have lastLink : G.Adj v.val.val.val (choose v).val.val.val :=
      Classical.choose_spec (chooseNeighbor v.val v.property)
    rw [←hit] at lastLink
    exact shared w.val v.val (choose w).val w.property v.property different firstLink lastLink
  have ledger := Fintype.card_le_of_injective choose once
  rw [Fintype.card_of_subtype C (fun _=>Iff.rfl),Fintype.card_of_subtype F (fun _=>Iff.rfl)] at ledger
  have rest : F.card=Fintype.card Z-U.card := by
    dsimp [F]
    rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ]
  change U.card≤Fintype.card Z at unionBound
  change CZ 0+CZ 1+CZ 2+CZ 3≤U.card+
    (S 0∩S 1).card+(S 0∩S 2).card+C.card+(S 1∩S 2).card+
    (S 1∩S 3).card+(S 2∩S 3).card at count
  omega


#print axioms shorten_with_reserve
end Erdos556External.C10ShortenEight
