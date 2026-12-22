module
public meta import Lean.PrivateName
import all Erdos556External.EndpointFourFan
import all Erdos556External.ShortOutsidePath
import Lean

/-! Private candidate, Christian Hissibini. Source r85 threshold170,
initial detour3..8, used by threshold116 and the coupled odd ramp.
This used version has the stronger margin4delta>=|V|+48. Only four
fixed path indices are counted; graphs are never enumerated. The
minimum route is recruited from actual paths in the full complement. -/
namespace Erdos556External.ShortOutsideEight
open SimpleGraph Erdos556.OddWindows PathExtension
open PathDoubleSweep (contacts)
open TwoPathExtension (Outside outsideEdge liftOutside outsideContacts)
open ThreeSegmentFan (Exterior)
open scoped Classical
universe u
set_option autoImplicit false

macro "shortFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortOutsidePath name.getId))

private theorem sum_four (f:Fin 4 → Nat):(∑r:Fin 4,f r)=f 0+f 1+f 2+f 3 := by
  have whole:(Finset.univ:Finset (Fin 4))={0,1,2,3}:=by decide
  simp [whole,Nat.add_assoc]

private def Band (i j:Nat):Prop:=
  j+1=i ∨ i+1=j ∨ (i ≤ 1 ∧ 8 ≤ j) ∨ (1 < i ∧ j ≤ 1)

private instance bandDecidable (i j:Nat):Decidable (Band i j):=by
  unfold Band
  infer_instance

private theorem neighbor_band {V:Type u} (G:SimpleGraph V) {allowed:V → Prop} {a b:V}
    (Q:Path G.Adj 10) (first:Q.vertex 0=a) (last:Q.vertex 9=b)
    (inside:∀t,allowed (Q.vertex t))
    (minimal:∀r,r<9 → ¬(shortFact% Erdos556External.ShortOutsidePath.Eligible) G.Adj allowed a b r)
    (i j:Fin 10) (adjacent:G.Adj (Q.vertex i) (Q.vertex j)):Band i.val j.val := by
  have ii:=i.isLt
  have ji:=j.isLt
  have different:i.val≠j.val:=by
    intro same
    have indices:i=j:=Fin.ext same
    subst j
    exact G.irrefl adjacent
  by_cases previous:j.val+1=i.val
  · exact Or.inl previous
  by_cases next:i.val+1=j.val
  · exact Or.inr (Or.inl next)
  by_cases order:i.val<j.val
  · have cannot:¬j.val+2 ≤ 9+i.val := by
      intro room
      exact (shortFact% Erdos556External.ShortOutsidePath.no_middle_chord)
        Q first last inside minimal i j (by omega) room adjacent
    exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
  · have cannot:¬i.val+2 ≤ 9+j.val := by
      intro room
      exact (shortFact% Erdos556External.ShortOutsidePath.no_middle_chord)
        Q first last inside minimal j i (by omega) room adjacent.symm
    exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))

/-- Actual exterior shortening with the exact eight-edge endpoint needed
by the three-segment linkage. The absence of an extension is explicit. -/
theorem shorten_eight {V:Type u} [Fintype V] {p q δ:Nat} (G:SimpleGraph V)
    (minimumDegree:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+48 ≤ 4*δ)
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
    obtain ⟨r,lo,hi,R,start,finish,support⟩:=ShortOutsidePath.shorten_nine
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
  have qEach (r:Fin 4):CQ r ≤ 4 := by
    have finiteIndices:∀a:Fin 4,
        (Finset.univ.filter (fun j:Fin 10=>Band (3*a.val) j.val)).card ≤ 4 := by decide
    have subset:(Finset.univ.filter (fun j:Fin 10=>G.Adj (T.vertex (pick r)) (T.vertex j))) ⊆
        Finset.univ.filter (fun j:Fin 10=>Band (3*r.val) j.val) := by
      intro j member
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      exact neighbor_band G T first last inside minimal (pick r) j (Finset.mem_filter.mp member).2
    have count:=Finset.card_le_card subset
    have physical: CQ r=(Finset.univ.filter (fun j:Fin 10=>G.Adj (T.vertex (pick r)) (T.vertex j))).card := by
      exact (fanFact% Erdos556External.TwoPathExtension.filter_card) _
    rw [physical]
    exact count.trans (finiteIndices r)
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
  have dense:Fintype.card Z+30 < CZ 0+CZ 1+CZ 2+CZ 3 := by
    have h0:=split 0
    have h1:=split 1
    have h2:=split 2
    have h3:=split 3
    have q0:=qEach 0
    have q1:=qEach 1
    have q2:=qEach 2
    have q3:=qEach 3
    rw [sum_four] at pBound
    omega
  have actualDense:Fintype.card Z+30 <
      Fintype.card {z:Z//G.Adj (T.vertex (pick 0)) z.val.val}+
      Fintype.card {z:Z//G.Adj (T.vertex (pick 1)) z.val.val}+
      Fintype.card {z:Z//G.Adj (T.vertex (pick 2)) z.val.val}+
      Fintype.card {z:Z//G.Adj (T.vertex (pick 3)) z.val.val} := by
    have transport (r:Fin 4):CZ r=Nat.card {z:Z//G.Adj (T.vertex (pick r)) z.val.val} := by
      dsimp only [CZ,outsideContacts,outsideEdge,W]
      exact @Fintype.card_eq_nat_card _ _
    have c0:CZ 0=Fintype.card {z:Z//G.Adj (T.vertex (pick 0)) z.val.val}:=(transport 0).trans Nat.card_eq_fintype_card
    have c1:CZ 1=Fintype.card {z:Z//G.Adj (T.vertex (pick 1)) z.val.val}:=(transport 1).trans Nat.card_eq_fintype_card
    have c2:CZ 2=Fintype.card {z:Z//G.Adj (T.vertex (pick 2)) z.val.val}:=(transport 2).trans Nat.card_eq_fintype_card
    have c3:CZ 3=Fintype.card {z:Z//G.Adj (T.vertex (pick 3)) z.val.val}:=(transport 3).trans Nat.card_eq_fintype_card
    rw [←c0,←c1,←c2,←c3]
    exact dense
  obtain ⟨fan⟩:=FourRowFans.recruit (V:=Z) (fun r z=>G.Adj (T.vertex (pick r)) z.val.val) actualDense
  have noRoom:¬(3*fan.second.val+1 ≤ 9+3*fan.first.val) := by
    intro room
    let z:=fan.witness 0
    have offT:∀j,T.vertex j≠z.val.val := by
      intro j same
      exact z.property j (Subtype.ext same)
    obtain ⟨r,_,lo,sh,R,start,finish,support⟩:=PathSegmentSplice.fresh_shortcut
      T (pick fan.first) (pick fan.second) (by have h:=fan.ordered;dsimp [pick];omega)
      (by simpa only [pick] using room) z.val.val offT (fan.firstEdges 0) (fan.secondEdges 0).symm
    apply minimal r sh
    refine ⟨lo,R,start.trans first,finish.trans last,?_⟩
    intro t i
    rcases support t with ⟨j,same⟩|same
    · rw [same];exact noP i j
    · rw [same];exact z.val.property i
  have firstIndex:fan.first=0:=Fin.ext (by have h:=fan.first.isLt;have h':=fan.second.isLt;omega)
  have lastIndex:fan.second=3:=Fin.ext (by have h:=fan.first.isLt;have h':=fan.second.isLt;omega)
  let x:Outside P:=⟨T.vertex 0,fun i=>noP i _⟩
  let y:Outside P:=⟨T.vertex 9,fun i=>noP i _⟩
  let w:Fin 4 → Outside P:=fun r=>(fan.witness ⟨r.val,by have h:=r.isLt;omega⟩).val
  have winj:Function.Injective w := by
    intro a b same
    have equal:=fan.injective (Subtype.ext same)
    exact Fin.ext (congrArg (fun z:Fin 6=>z.val) equal)
  have firstEdges (r:Fin 4):G.Adj x.val (w r).val := by
    have e:=fan.firstEdges ⟨r.val,by have h:=r.isLt;omega⟩
    rw [firstIndex] at e
    exact e
  have lastEdges (r:Fin 4):G.Adj y.val (w r).val := by
    have e:=fan.secondEdges ⟨r.val,by have h:=r.isLt;omega⟩
    rw [lastIndex] at e
    exact e
  obtain ⟨R,start,finish,support⟩:=EndpointFourFan.short_four G minimumDegree (by omega) P absent x y
    (by intro same
        have eq:(0:Fin 10)=(9:Fin 10):=T.injective (congrArg Subtype.val same)
        have values:(0:Nat)=9:=congrArg (fun z:Fin 10=>z.val) eq
        omega)
    w winj firstEdges lastEdges
  exact minimal 4 (by omega) ⟨by omega,R,start.trans first,finish.trans last,fun j i=>support i j⟩

#check shorten_eight
#print axioms shorten_eight
end Erdos556External.ShortOutsideEight
