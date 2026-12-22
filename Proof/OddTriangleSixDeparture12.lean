module
import all OddTriangleSixDetour12

namespace Erdos556External.OddTriangleSixDeparture12
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u

private def reverseWitnesses {Z : Type u} {row : Fin 4→Z→Prop}
    (W : FourRowNonconsecutive.Witnesses row 2) : FourRowNonconsecutive.Witnesses row 2 :=
  ⟨W.first,W.last,W.gap,fun i=>W.vertices i.rev,
    fun _ _ eq=>Fin.rev_injective (W.distinct eq),fun i=>W.starts i.rev,fun i=>W.ends i.rev⟩

private theorem contacts_in {V : Type u} {edge : V→V→Prop}
    (Q : Path edge 7) (x : V) (S : Finset (Fin 7)) (within : ∀ i,edge x (Q.vertex i)→i∈S) :
    contacts Q x≤S.card := by
  classical
  change Fintype.card {i : Fin 7 // edge x (Q.vertex i)}≤S.card
  rw [(fanFact% Erdos556External.TwoPathExtension.filter_card)]
  exact Finset.card_le_card (fun i hi=>within i (Finset.mem_filter.mp hi).2)

private theorem covered_neighbor {Z : Type u} [Fintype Z]
    (row : Fin 4→Z→Prop) (property : Z→Prop)
    (extra : 2≤Fintype.card {z // property z})
    (coverage : ∀ x y,(∀ r,¬row r x) → (∀ r,¬row r y) → x=y) :
    ∃ x,property x ∧ ∃ r,row r x := by
  by_contra! absent
  have injective : Function.Injective (fun _ : {z // property z} => ()) :=
    fun a b _=>Subtype.ext (coverage a.val b.val (absent a.val a.property) (absent b.val b.property))
  have small := Fintype.card_le_of_injective _ injective
  rw [Fintype.card_unit] at small
  omega

private theorem close_with_neighbor {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (b x : Exterior P Q apart) (different : b.val.val≠x.val.val)
    (b0 : G.Adj b.val.val (Q.vertex 0)) (b2 : G.Adj b.val.val (Q.vertex 2))
    (b4 : G.Adj b.val.val (Q.vertex 4)) (b6 : G.Adj b.val.val (Q.vertex 6))
    (x1 : G.Adj (Q.vertex 1) x.val.val)
    (way : G.Adj x.val.val (Q.vertex 3) ∨
      (G.Adj x.val.val (Q.vertex 5) ∧ G.Adj (Q.vertex 5) (Q.vertex 2))) :
    OutsideExtension P Q := by
  have bFresh (i : Fin 7) : Q.vertex i≠b.val.val := fun eq=>b.property i (Subtype.ext eq)
  have xFresh (i : Fin 7) : Q.vertex i≠x.val.val := fun eq=>x.property i (Subtype.ext eq)
  have qDistinct (i j : Fin 7) : Q.vertex i=Q.vertex j ↔ i=j := Q.injective.eq_iff
  rcases way with x3|⟨x5,back⟩
  · let order := [Q.vertex 0,b.val.val,Q.vertex 2,Q.vertex 1,x.val.val,
        Q.vertex 3,Q.vertex 4,Q.vertex 5,Q.vertex 6]
    have once : order.Nodup := by
      simp [order,List.nodup_cons,qDistinct,bFresh,xFresh,fun i=>(bFresh i).symm,
        fun i=>(xFresh i).symm,different]
    have edges : Erdos556Splices.Chain G.Adj order :=
      .cons b0.symm (.cons b2 (.cons (Q.step 1).symm (.cons x1 (.cons x3
        (.cons (Q.step 3) (.cons (Q.step 4) (.cons (Q.step 5) (.single _))))))))
    let R : Path G.Adj 9 := Erdos556.IndexedPaths.ofList order ⟨once,edges⟩ rfl
    refine ⟨2,by decide,by decide,R,rfl,rfl,?_⟩
    intro i j
    have support : R.vertex j∈order := List.getElem_mem _
    simp only [order,List.mem_cons,List.not_mem_nil,or_false] at support
    rcases support with s|s|s|s|s|s|s|s|s <;> rw [s]
    · exact apart i 0
    · exact b.val.property i
    · exact apart i 2
    · exact apart i 1
    · exact x.val.property i
    · exact apart i 3
    · exact apart i 4
    · exact apart i 5
    exact apart i 6
  let order := [Q.vertex 0,Q.vertex 1,x.val.val,Q.vertex 5,Q.vertex 2,
      Q.vertex 3,Q.vertex 4,b.val.val,Q.vertex 6]
  have once : order.Nodup := by
    simp [order,List.nodup_cons,qDistinct,bFresh,xFresh,fun i=>(bFresh i).symm,
      fun i=>(xFresh i).symm,Ne.symm different]
  have edges : Erdos556Splices.Chain G.Adj order :=
    .cons (Q.step 0) (.cons x1 (.cons x5 (.cons back (.cons (Q.step 2)
      (.cons (Q.step 3) (.cons b4.symm (.cons b6 (.single _))))))))
  let R : Path G.Adj 9 := Erdos556.IndexedPaths.ofList order ⟨once,edges⟩ rfl
  refine ⟨2,by decide,by decide,R,rfl,rfl,?_⟩
  intro i j
  have support : R.vertex j∈order := List.getElem_mem _
  simp only [order,List.mem_cons,List.not_mem_nil,or_false] at support
  rcases support with s|s|s|s|s|s|s|s|s <;> rw [s]
  · exact apart i 0
  · exact apart i 1
  · exact x.val.property i
  · exact apart i 5
  · exact apart i 2
  · exact apart i 3
  · exact apart i 4
  · exact b.val.property i
  exact apart i 6

private theorem mixed_chords {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) (b : V)
    (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (b0 : G.Adj b (Q.vertex 0)) (b2 : G.Adj b (Q.vertex 2))
    (b4 : G.Adj b (Q.vertex 4)) (b6 : G.Adj b (Q.vertex 6))
    (exactBudget : 7≤contacts Q (Q.vertex 1)+contacts Q (Q.vertex 2)) :
    G.Adj (Q.vertex 1) (Q.vertex 4) ∧ G.Adj (Q.vertex 2) (Q.vertex 5) := by
  have no13 : ¬G.Adj (Q.vertex 1) (Q.vertex 3) := free _ _ _ (Q.step 1).symm (Q.step 2)
  have n20 : ¬G.Adj (Q.vertex 2) (Q.vertex 0) := free _ _ _ b2 b0
  have n24 : ¬G.Adj (Q.vertex 2) (Q.vertex 4) := free _ _ _ b2 b4
  have n26 : ¬G.Adj (Q.vertex 2) (Q.vertex 6) := free _ _ _ b2 b6
  have twoBound (hit : ∀ i : Fin 7,G.Adj (Q.vertex 2) (Q.vertex i) → i∈({1,3,5} : Finset (Fin 7))) :
      contacts Q (Q.vertex 2)≤3 :=
    (contacts_in Q (Q.vertex 2) _ hit).trans (by decide)
  have subsetTwo (i : Fin 7) (edge : G.Adj (Q.vertex 2) (Q.vertex i)) :
      i∈({1,3,5} : Finset (Fin 7)) := by
    have options : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (n20 edge)
    · decide
    · exact False.elim (G.irrefl edge)
    · decide
    · exact False.elim (n24 edge)
    · decide
    exact False.elim (n26 edge)
  have capTwo := twoBound subsetTwo
  have not15 : ¬G.Adj (Q.vertex 1) (Q.vertex 5) := by
    intro yes
    have n14 : ¬G.Adj (Q.vertex 1) (Q.vertex 4) :=
      fun edge=>free _ _ _ edge yes (Q.step 4)
    have n16 : ¬G.Adj (Q.vertex 1) (Q.vertex 6) :=
      fun edge=>free _ _ _ yes edge (Q.step 5)
    have capOne : contacts Q (Q.vertex 1)≤3 := by
      apply (contacts_in Q (Q.vertex 1) ({0,2,5} : Finset (Fin 7)) ?_).trans (by decide)
      intro i edge
      have options : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
      rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide
      · exact False.elim (G.irrefl edge)
      · decide
      · exact False.elim (no13 edge)
      · exact False.elim (n14 edge)
      · decide
      exact False.elim (n16 edge)
    omega
  have subsetOne (i : Fin 7) (edge : G.Adj (Q.vertex 1) (Q.vertex i)) :
      i∈({0,2,4,6} : Finset (Fin 7)) := by
    have options : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact False.elim (G.irrefl edge)
    · decide
    · exact False.elim (no13 edge)
    · decide
    · exact False.elim (not15 edge)
    decide
  have capOne : contacts Q (Q.vertex 1)≤4 :=
    (contacts_in Q (Q.vertex 1) _ subsetOne).trans (by decide)
  constructor
  · by_contra! no
    have pay := contacts_in Q (Q.vertex 1) (({0,2,4,6} : Finset (Fin 7)).erase 4)
      (fun i hit=>Finset.mem_erase.mpr ⟨fun eq=>no (eq ▸ hit),subsetOne i hit⟩)
    have bound : (({0,2,4,6} : Finset (Fin 7)).erase 4).card=3 := by decide
    omega
  by_contra! no
  have pay := contacts_in Q (Q.vertex 2) (({1,3,5} : Finset (Fin 7)).erase 5)
    (fun i hit=>Finset.mem_erase.mpr ⟨fun eq=>no (eq ▸ hit),subsetTwo i hit⟩)
  have bound : (({1,3,5} : Finset (Fin 7)).erase 5).card=2 := by decide
  omega

private theorem close_via_right_fan {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (x d : Exterior P Q apart) (x1 : G.Adj (Q.vertex 1) x.val.val)
    (xd : G.Adj x.val.val d.val.val) (d4 : G.Adj d.val.val (Q.vertex 4))
    (chord : G.Adj (Q.vertex 2) (Q.vertex 5)) : OutsideExtension P Q := by
  have different : x.val.val≠d.val.val := fun eq=>G.irrefl (eq ▸ xd)
  have dFresh (i : Fin 7) : Q.vertex i≠d.val.val := fun eq=>d.property i (Subtype.ext eq)
  have xFresh (i : Fin 7) : Q.vertex i≠x.val.val := fun eq=>x.property i (Subtype.ext eq)
  have qDistinct (i j : Fin 7) : Q.vertex i=Q.vertex j ↔ i=j := Q.injective.eq_iff
  let order := [Q.vertex 0,Q.vertex 1,x.val.val,d.val.val,Q.vertex 4,
      Q.vertex 3,Q.vertex 2,Q.vertex 5,Q.vertex 6]
  have once : order.Nodup := by
    simp [order,List.nodup_cons,qDistinct,dFresh,xFresh,fun i=>(dFresh i).symm,
      fun i=>(xFresh i).symm,different]
  have edges : Erdos556Splices.Chain G.Adj order :=
    .cons (Q.step 0) (.cons x1 (.cons xd (.cons d4 (.cons (Q.step 3).symm
      (.cons (Q.step 2).symm (.cons chord (.cons (Q.step 5) (.single _))))))))
  let R : Path G.Adj 9 := Erdos556.IndexedPaths.ofList order ⟨once,edges⟩ rfl
  refine ⟨2,by decide,by decide,R,rfl,rfl,?_⟩
  intro i j
  have support : R.vertex j∈order := List.getElem_mem _
  simp only [order,List.mem_cons,List.not_mem_nil,or_false] at support
  rcases support with s|s|s|s|s|s|s|s|s <;> rw [s]
  · exact apart i 0
  · exact apart i 1
  · exact x.val.property i
  · exact d.val.property i
  · exact apart i 4
  · exact apart i 3
  · exact apart i 2
  · exact apart i 5
  exact apart i 6

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+12≤4*δ)
    (room : p+16≤2*δ)
    (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let Z := Exterior P Q apart
    let T := liftOutside P Q apart
    let W (h : Nat) (fit : h+3≤6) (r : Fin 4) (z : Z) :=
      G.Adj (firstRows T h fit r).val z.val.val
    have equip (h : Nat) (fit : h+3≤6) :
        ∃ fan : FourRowNonconsecutive.Witnesses (W h fit) 2,
          4≤contacts Q (fan.vertices 0).val.val := by
      obtain ⟨fan⟩ := OddTriangleSixDetour12.recruit G minimum margin free P Q apart
        noStandard noDetour h fit
      obtain ⟨large,_,_,_⟩ := OddTriangleSixDetour12.cover G minimum margin free P Q apart
        noStandard noDetour h fit fan
      rcases large with first|last
      · exact ⟨fan,first⟩
      exact ⟨reverseWitnesses fan,last⟩
    have oddFree {b : Z} (b0 : G.Adj b.val.val (Q.vertex 0)) (b2 : G.Adj b.val.val (Q.vertex 2))
        (b4 : G.Adj b.val.val (Q.vertex 4)) (j : Fin 7)
        (hit : G.Adj b.val.val (Q.vertex j)) : j.val%2=0 := by
      have alternatives : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
      rcases alternatives with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide
      · exact False.elim (free _ _ _ (Q.step 0) b0.symm hit.symm)
      · decide
      · exact False.elim (free _ _ _ (Q.step 2) b2.symm hit.symm)
      · decide
      · exact False.elim (free _ _ _ (Q.step 4) b4.symm hit.symm)
      decide
    have q1cap : contacts Q (Q.vertex 1)≤5 := by
      apply (contacts_in Q (Q.vertex 1) (((Finset.univ : Finset (Fin 7)).erase 1).erase 3) ?_).trans (by decide)
      intro r hit
      exact Finset.mem_erase.mpr ⟨fun eq=>by
        subst r
        exact free _ _ _ (Q.step 1).symm (Q.step 2) hit,
        Finset.mem_erase.mpr ⟨fun eq=>G.irrefl (eq ▸ hit),Finset.mem_univ _⟩⟩
    have outsideStock : 2≤Fintype.card {z : Z // G.Adj (Q.vertex 1) z.val.val} := by
      let node : Outside P := ⟨Q.vertex 1,fun k=>apart k 1⟩
      have toP := BicycleLengthBound.contacts_sparse G P noStandard (Q.vertex 1) (fun k=>apart k 1)
      have split := ShortWindowDetours.two_path_degree_split G P Q apart node
      have count := ShortWindowDetours.exterior_contacts G P Q apart node
      change degree G.Adj (Q.vertex 1)=contacts P (Q.vertex 1)+contacts Q (Q.vertex 1)+
        outsideContacts T node at split
      change outsideContacts T node=Nat.card {z : Z // G.Adj (Q.vertex 1) z.val.val} at count
      rw [Nat.card_eq_fintype_card] at count
      have stock := minimum (Q.vertex 1)
      omega
    obtain ⟨leftFan,bFull⟩ := equip 0 (by decide)
    let b := leftFan.vertices 0
    let c := leftFan.vertices 1
    obtain ⟨b0,b2,b4,b6⟩ := OddTriangleSixDetour12.four_hits_even G P Q apart noDetour b bFull
    obtain ⟨_,leftMixed,_,leftDisjoint⟩ := OddTriangleSixDetour12.cover G minimum margin free P Q apart
      noStandard noDetour 0 (by decide) leftFan
    have leftEndpoints : leftFan.first=0 ∧ leftFan.last=2 := by
      have first := oddFree b0 b2 b4 ⟨0+leftFan.first.val,by have t:=leftFan.first.isLt;omega⟩
        (leftFan.starts 0).symm
      have last := oddFree b0 b2 b4 ⟨0+leftFan.last.val,by have t:=leftFan.last.isLt;omega⟩
        (leftFan.ends 0).symm
      change (0+leftFan.first.val)%2=0 at first
      change (0+leftFan.last.val)%2=0 at last
      have gap := leftFan.gap
      exact ⟨Fin.ext (by change leftFan.first.val=0;omega),
        Fin.ext (by change leftFan.last.val=2;omega)⟩
    have contactTwo (i : Fin 2) : G.Adj (leftFan.vertices i).val.val (Q.vertex 2) := by
      have link := leftFan.ends i
      rw [leftEndpoints.2] at link
      exact link.symm
    have different (x : Z) (adjacent : G.Adj (Q.vertex 1) x.val.val) :
        b.val.val≠x.val.val := by
      intro eq
      exact free _ _ _ (Q.step 0) b0.symm (eq.symm ▸ adjacent)
    by_cases c4 : G.Adj c.val.val (Q.vertex 4)
    · let middleFan : FourRowNonconsecutive.Witnesses (W 1 (by decide)) 2 :=
        ⟨1,3,by decide,leftFan.vertices,leftFan.distinct,fun i=>(contactTwo i).symm,fun i=>by
          have choices : i=0 ∨ i=1 := by omega
          rcases choices with rfl|rfl
          · exact b4.symm
          exact c4.symm⟩
      obtain ⟨_,_,coverage,_⟩ := OddTriangleSixDetour12.cover G minimum margin free P Q apart
        noStandard noDetour 1 (by decide) middleFan
      obtain ⟨x,x1,r,hit⟩ := covered_neighbor _ _ outsideStock coverage
      have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
      rcases options with rfl|rfl|rfl|rfl
      · exact leftDisjoint 0 2 (by decide) x ⟨hit,x1⟩
      · exact leftDisjoint 1 2 (by decide) x ⟨hit,x1⟩
      · exact leftDisjoint 3 2 (by decide) x ⟨hit,x1⟩
      exact noDetour (close_with_neighbor G P Q apart b x (different x x1) b0 b2 b4 b6 x1 (Or.inl hit.symm))
    have cSmall : contacts Q c.val.val<4 := by
      by_contra! large
      exact c4 (OddTriangleSixDetour12.four_hits_even G P Q apart noDetour c large).2.2.1
    obtain ⟨chord14,chord25⟩ := mixed_chords G Q b.val.val free b0 b2 b4 b6 (leftMixed (Or.inr cSmall))
    obtain ⟨rightFan,dFull⟩ := equip 3 (by decide)
    let d := rightFan.vertices 0
    obtain ⟨d0,d2,d4,_⟩ := OddTriangleSixDetour12.four_hits_even G P Q apart noDetour d dFull
    have rFirst : rightFan.first=1 := by
      have first := oddFree d0 d2 d4 ⟨3+rightFan.first.val,by have t:=rightFan.first.isLt;omega⟩
        (rightFan.starts 0).symm
      have last := oddFree d0 d2 d4 ⟨3+rightFan.last.val,by have t:=rightFan.last.isLt;omega⟩
        (rightFan.ends 0).symm
      change (3+rightFan.first.val)%2=0 at first
      change (3+rightFan.last.val)%2=0 at last
      have gap := rightFan.gap
      exact Fin.ext (by change rightFan.first.val=1;omega)
    have contactFour (i : Fin 2) : G.Adj (rightFan.vertices i).val.val (Q.vertex 4) := by
      have link := rightFan.starts i
      rw [rFirst] at link
      exact link.symm
    obtain ⟨_,_,coverage,_⟩ := OddTriangleSixDetour12.cover G minimum margin free P Q apart
      noStandard noDetour 3 (by decide) rightFan
    obtain ⟨x,x1,r,hit⟩ := covered_neighbor _ _ outsideStock coverage
    have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    rcases options with rfl|rfl|rfl|rfl
    · exact noDetour (close_via_right_fan G P Q apart x (rightFan.vertices 0)
        x1 hit.symm (contactFour 0) chord25)
    · exact noDetour (close_via_right_fan G P Q apart x (rightFan.vertices 1)
        x1 hit.symm (contactFour 1) chord25)
    · exact free _ _ _ chord14 x1 hit
    exact noDetour (close_with_neighbor G P Q apart b x (different x x1) b0 b2 b4 b6 x1
      (Or.inr ⟨hit.symm,chord25.symm⟩))
  exact Or.inl (Classical.byContradiction noStandard)

#print axioms extend
end Erdos556External.OddTriangleSixDeparture12
