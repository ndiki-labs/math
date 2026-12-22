module
public meta import Lean.PrivateName
import all Erdos556External.ShortOutsideEight
import all OddShortenNine14
import all OddEndpointFourFan14
import Lean

/-! Christian Hissibini, private. The short-path reduction at surplus 17 needed for the ramp starting at m=70. -/

namespace Erdos556External.OddShortenEightTriangle14
open SimpleGraph Erdos556.OddWindows PathExtension
open PathDoubleSweep (contacts)
open TwoPathExtension (Outside outsideEdge liftOutside outsideContacts)
open ThreeSegmentFan (Exterior)
open scoped Classical
universe u
set_option autoImplicit false

macro "finite21ShortOutsideEightFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortOutsideEight name.getId))

private abbrev Band := (finite21ShortOutsideEightFact% Erdos556External.ShortOutsideEight.Band)

theorem shorten_eight {V:Type u} [Fintype V] {p q δ:Nat} (G:SimpleGraph V)
    (minimumDegree:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+14 ≤ 4*δ)
    (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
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
    obtain ⟨r,lo,hi,R,start,finish,support⟩:=OddShortenNine14.shorten_nine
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
  have qEach (r:Fin 4):CQ r ≤ (if r=0 ∨ r=3 then 3 else 4) := by
    have finiteIndices:∀a:Fin 4,
        (Finset.univ.filter (fun j:Fin 10=>Band (3*a.val) j.val)).card ≤ (if a=0 ∨ a=3 then 3 else 4) := by decide +kernel
    have subset:(Finset.univ.filter (fun j:Fin 10=>G.Adj (T.vertex (pick r)) (T.vertex j))) ⊆
        Finset.univ.filter (fun j:Fin 10=>Band (3*r.val) j.val) := by
      intro j member
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      exact (finite21ShortOutsideEightFact% Erdos556External.ShortOutsideEight.neighbor_band) G T first last inside minimal (pick r) j (Finset.mem_filter.mp member).2
    have count:=Finset.card_le_card subset
    have physical: CQ r=(Finset.univ.filter (fun j:Fin 10=>G.Adj (T.vertex (pick r)) (T.vertex j))).card := by
      exact (fanFact% Erdos556External.TwoPathExtension.filter_card) _
    rw [physical]
    exact count.trans (finiteIndices r)
  have qZero : CQ 0≤2 := by
    let A := Finset.univ.filter (fun j : Fin 10=>G.Adj (T.vertex 0) (T.vertex j))
    have physical : CQ 0=A.card := (fanFact% Erdos556External.TwoPathExtension.filter_card) _
    rw [physical]
    have limited (j : Fin 10) (member : j∈A) : Band 0 j.val :=
      (finite21ShortOutsideEightFact% Erdos556External.ShortOutsideEight.neighbor_band)
        G T first last inside minimal 0 j (Finset.mem_filter.mp member).2
    have bound (j : Fin 10) (absent : ¬G.Adj (T.vertex 0) (T.vertex j))
        (cert : (Finset.univ.filter (fun i : Fin 10=>Band 0 i.val ∧ i≠j)).card≤2) :
        A.card≤2 := by
      apply (Finset.card_le_card ?_).trans cert
      intro i member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,limited i member,
        fun equal=>absent (equal ▸ (Finset.mem_filter.mp member).2)⟩
    by_cases edge : G.Adj (T.vertex 0) (T.vertex 8)
    · have miss : ¬G.Adj (T.vertex 0) (T.vertex 9) :=
        fun next=>free _ _ _ edge next (T.step 8)
      exact bound 9 miss (by decide +kernel)
    exact bound 8 edge (by decide +kernel)
  have qNine : CQ 3≤2 := by
    let A := Finset.univ.filter (fun j : Fin 10=>G.Adj (T.vertex 9) (T.vertex j))
    have physical : CQ 3=A.card := (fanFact% Erdos556External.TwoPathExtension.filter_card) _
    rw [physical]
    have limited (j : Fin 10) (member : j∈A) : Band 9 j.val :=
      (finite21ShortOutsideEightFact% Erdos556External.ShortOutsideEight.neighbor_band)
        G T first last inside minimal 9 j (Finset.mem_filter.mp member).2
    have bound (j : Fin 10) (absent : ¬G.Adj (T.vertex 9) (T.vertex j))
        (cert : (Finset.univ.filter (fun i : Fin 10=>Band 9 i.val ∧ i≠j)).card≤2) :
        A.card≤2 := by
      apply (Finset.card_le_card ?_).trans cert
      intro i member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,limited i member,
        fun equal=>absent (equal ▸ (Finset.mem_filter.mp member).2)⟩
    by_cases edge : G.Adj (T.vertex 9) (T.vertex 0)
    · have miss : ¬G.Adj (T.vertex 9) (T.vertex 1) :=
        fun next=>free _ _ _ edge next (T.step 0)
      exact bound 1 miss (by decide +kernel)
    exact bound 0 edge (by decide +kernel)
  have qInternal (r : Fin 4) (internal : r=1 ∨ r=2) : CQ r≤3 := by
    let A := Finset.univ.filter (fun j : Fin 10=>G.Adj (T.vertex (pick r)) (T.vertex j))
    have physical : CQ r=A.card := (fanFact% Erdos556External.TwoPathExtension.filter_card) _
    rw [physical]
    have limited (j : Fin 10) (member : j∈A) : Band (3*r.val) j.val :=
      (finite21ShortOutsideEightFact% Erdos556External.ShortOutsideEight.neighbor_band)
        G T first last inside minimal (pick r) j (Finset.mem_filter.mp member).2
    have bound (j : Fin 10) (absent : ¬G.Adj (T.vertex (pick r)) (T.vertex j))
        (cert : (Finset.univ.filter (fun i : Fin 10=>Band (3*r.val) i.val ∧ i≠j)).card≤3) :
        A.card≤3 := by
      apply (Finset.card_le_card ?_).trans cert
      intro i member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,limited i member,
        fun equal=>absent (equal ▸ (Finset.mem_filter.mp member).2)⟩
    by_cases edge : G.Adj (T.vertex (pick r)) (T.vertex 0)
    · have miss : ¬G.Adj (T.vertex (pick r)) (T.vertex 1) :=
        fun next=>free _ _ _ edge next (T.step 0)
      apply bound 1 miss
      rcases internal with rfl|rfl <;> decide +kernel
    apply bound 0 edge
    rcases internal with rfl|rfl <;> decide +kernel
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
    obtain ⟨R,start,finish,support⟩ := OddEndpointFourFan14.short_four G minimumDegree (by omega) P absent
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
  have q0:=qZero
  have q1:=qInternal 1 (Or.inl rfl)
  have q2:=qInternal 2 (Or.inr rfl)
  have q3:=qNine
  rw [(finite21ShortOutsideEightFact% Erdos556External.ShortOutsideEight.sum_four)] at pBound
  rw [←counted 0,←counted 1,←counted 2,←counted 3] at count
  omega

#print axioms shorten_eight

end Erdos556External.OddShortenEightTriangle14
