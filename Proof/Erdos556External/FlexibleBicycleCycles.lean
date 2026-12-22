module
import all Erdos556External.CoupledBicycleAdvance

/-! Private selected flexible structural consumer, Christian Hissibini.
The proof variant changes only the parameter allowance m<=12b in the
three-segment contact count and reaches any target14..2m+4. All actual
six witnesses, disjoint interiors, exterior paths, shortening, growth,
linkages and components (including one/two) remain constructed.
One public graph consumer; auxiliary constructions are private.
DRAFT until all kernel/type/axiom/admission gates pass. -/
namespace Erdos556External.FlexibleBicycleCycles
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open TwoPathExtension (degree)
open scoped Classical
universe u
set_option autoImplicit false

namespace Extension
open PathExtension
open PathDoubleSweep (contacts)
open TwoPathExtension (Outside outsideEdge liftOutside OutsideExtension outsideContacts)
open ThreeSegmentFan (Exterior)
private theorem sum_six (f:Fin 6 → Nat):
    (∑r:Fin 6,f r)=f 0+f 1+f 2+f 3+f 4+f 5 := by
  have whole:(Finset.univ:Finset (Fin 6))={0,1,2,3,4,5}:=by decide
  simp [whole,Nat.add_assoc]

private theorem extend_large {V:Type u} [Fintype V] {p q δ b m:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:20 ≤ b)
    (order:4*m ≤ Fintype.card V+6) (pCap:p ≤ 2*m+1) (mCap:m ≤ 12*b)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (pLong:61 ≤ p) (qLong:7 ≤ q) (length:3*q+6 ≤ p):
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases extended:Extends P
  · exact Or.inl extended
  right
  by_contra absent
  obtain ⟨k,room,B,positions,⟨fan⟩⟩:=ThreeSegmentFan.recruit G minimum margin bLong
    P Q apart extended pLong qLong length
  let T:=liftOutside P Q apart
  let Z:=Exterior P Q apart
  let v:Fin 6 → V:=fun r=>(fan.witness r).val.val
  let CP:Fin 6 → Nat:=fun r=>contacts P (v r)
  let CQ:Fin 6 → Nat:=fun r=>contacts Q (v r)
  let CZ:Fin 6 → Nat:=fun r=>outsideContacts T (fan.witness r).val
  have noLift:¬Extends T:=ShortWindowDetours.no_lifted_extension P Q apart absent
  have different:Function.Injective v := by
    intro a b same
    exact fan.injective (Subtype.ext (Subtype.ext same))
  have anchorFresh:∀i,P.vertex i≠B.vertex fan.first := by
    intro i
    rw [positions fan.first]
    exact apart i _
  have pPair (a b:Fin 6) (ab:a≠b):2*(CP a+CP b) < p+6 := by
    by_contra tooMany
    exact extended (CommonNeighborExtension.extend_through_common (fun _ _ h=>h.symm)
      (fun _ h=>G.irrefl h) P (v a) (v b) (B.vertex fan.first)
      (fun same=>ab (different same)) (fan.witness a).val.property (fan.witness b).val.property
      anchorFresh (fan.firstEdges a).symm (fan.firstEdges b)
      (by change p+6 ≤ 2*(CP a+CP b);omega))
  have pBound:2*(∑r:Fin 6,CP r) ≤ 3*p+15 := by
    have h01:=pPair 0 1 (by decide)
    have h23:=pPair 2 3 (by decide)
    have h45:=pPair 4 5 (by decide)
    rw [sum_six]
    omega
  have qEach (r:Fin 6):2*CQ r ≤ q+2 := by
    have sparse:=BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift (fan.witness r).val (fan.witness r).property
    have physical:contacts (edge:=(GraphPathComponents.outsideGraph G P).Adj)
        T (fan.witness r).val=CQ r:=Fintype.card_congr (Equiv.refl _)
    rw [physical] at sparse
    exact sparse
  have qBound:(∑r:Fin 6,CQ r) ≤ 3*q+6 := by
    have h0:=qEach 0
    have h1:=qEach 1
    have h2:=qEach 2
    have h3:=qEach 3
    have h4:=qEach 4
    have h5:=qEach 5
    rw [sum_six]
    omega
  have zBound:(∑r:Fin 6,CZ r) ≤ Fintype.card Z := by
    have bound:=ShortWindowDetours.neighbourhoods_card_bound G P Q apart k room B positions fan absent
    have transport (r:Fin 6):CZ r=Fintype.card {z:Z // G.Adj (v r) z.val.val}:=
      (ShortWindowDetours.exterior_contacts G P Q apart (fan.witness r).val).trans Nat.card_eq_fintype_card
    rw [sum_six]
    rw [transport 0,transport 1,transport 2,transport 3,transport 4,transport 5]
    simpa only [sum_six,Fintype.card_eq_nat_card,Z,v] using bound
  have lower:6*δ ≤ (∑r:Fin 6,CP r)+(∑r:Fin 6,CQ r)+(∑r:Fin 6,CZ r) := by
    have each (r:Fin 6):δ ≤ CP r+CQ r+CZ r := by
      have minimum':=minimum (v r)
      have split:=ShortWindowDetours.two_path_degree_split G P Q apart (fan.witness r).val
      change TwoPathExtension.degree G.Adj (v r)=CP r+CQ r+CZ r at split
      omega
    have h0:=each 0
    have h1:=each 1
    have h2:=each 2
    have h3:=each 3
    have h4:=each 4
    have h5:=each 5
    simp only [sum_six]
    omega
  have physicalOrder:Fintype.card V=p+q+2+Fintype.card Z := by
    have first:=TwoPathExtension.card_outside P
    have second:=TwoPathExtension.card_outside T
    simp only [Fintype.card_eq_nat_card] at first second ⊢
    change Nat.card (Outside P)=q+1+Nat.card Z at second
    omega
  omega

/-- Both branches, preserving the actual full exterior of P. -/
private theorem extend {V:Type u} [Fintype V] {p q δ b m:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:20 ≤ b)
    (order:4*m ≤ Fintype.card V+6) (pCap:p ≤ 2*m+1) (mCap:m ≤ 12*b)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (pLong:61 ≤ p) (qLong:3 ≤ q) (length:3*q+6 ≤ p):
    Extends P ∨ OutsideExtension P Q := by
  by_cases small:q ≤ 6
  · exact TwoPathExtension.small_outside_extension (fun _ _ h=>h.symm) (fun _ h=>G.irrefl h)
      minimum (by omega) P Q apart qLong small
  · exact extend_large G minimum margin bLong order pCap mCap P Q apart pLong (by omega) length


end Extension

namespace Growth
open PathExtension
open TwoPathExtension (OutsideExtension bridge_detour)
private theorem grow_by_gap {V:Type u} [Fintype V] {p δ b m target:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:20 ≤ b)
    (order:4*m ≤ Fintype.card V+6) (pCap:p ≤ 2*m+1) (mCap:m ≤ 12*b)
    (P:Path G.Adj (p+1)) (absent:¬Extends P) (pLong:61 ≤ p)
    (length:3*target ≤ p) (u v:V) (gap q:Nat) (sum:q+gap=target) (long:3 ≤ q)
    (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (first:Q.vertex ⟨0,by omega⟩=u) (last:Q.vertex ⟨q,by omega⟩=v):
    ∃r:Nat,target-1 ≤ r ∧ r ≤ target ∧ ∃R:Path G.Adj (r+1),
      R.vertex ⟨0,by omega⟩=u ∧ R.vertex ⟨r,by omega⟩=v ∧
      ∀i j,P.vertex i≠R.vertex j := by
  induction gap using Nat.strong_induction_on generalizing q with
  | ind gap ih =>
    by_cases near:target ≤ q+1
    · exact ⟨q,by omega,by omega,Q,first,last,apart⟩
    · have bound:3*q+6 ≤ p := by omega
      rcases Extension.extend G minimum margin bLong order pCap mCap P Q apart
          pLong long bound with ready|outside
      · exact False.elim (absent ready)
      · obtain ⟨d,dl,du,R,rf,rl,rapart⟩:=outside
        apply ih (target-(q+d)) (by omega) (q+d) (by omega) (by omega) R rapart
        · exact rf.trans first
        · exact rl.trans last

/-- Actual growth, with no supplied growth oracle or maximal-path certificate. -/
private theorem grow_outside {V:Type u} [Fintype V] {p q δ b m target:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:20 ≤ b)
    (order:4*m ≤ Fintype.card V+6) (pCap:p ≤ 2*m+1) (mCap:m ≤ 12*b)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (absent:¬Extends P) (pLong:61 ≤ p) (long:3 ≤ q) (short:q ≤ target)
    (length:3*target ≤ p):
    ∃r:Nat,target-1 ≤ r ∧ r ≤ target ∧ ∃R:Path G.Adj (r+1),
      R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
      ∀i j,P.vertex i≠R.vertex j := by
  exact grow_by_gap G minimum margin bLong order pCap mCap P absent pLong length
    (Q.vertex ⟨0,by omega⟩) (Q.vertex ⟨q,by omega⟩) (target-q) q (by omega) long Q apart rfl rfl

/-- A recruited short exterior route and its two physical attachments
force a one/two-edge extension at the three-segment separation. -/
private theorem extend_from_exterior_route {V:Type u} [Fintype V] {p q δ b m:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:20 ≤ b)
    (order:4*m ≤ Fintype.card V+6) (pCap:p ≤ 2*m+1) (mCap:m ≤ 12*b)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (i j:Fin (p+1)) (pLong:61 ≤ p) (long:3 ≤ q) (short:i.val+q ≤ j.val)
    (length:3*(j.val-i.val) ≤ p)
    (enter:G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave:G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)):Extends P := by
  by_cases ready:Extends P
  · exact ready
  · obtain ⟨r,lower,upper,R,first,last,rapart⟩:=grow_outside G minimum margin bLong order pCap mCap
      P Q apart ready pLong long (target:=j.val-i.val) (by omega) length
    apply bridge_detour P R rapart i j (by omega) (by omega) (by omega)
    · rw [first];exact enter
    · rw [last];exact leave


end Growth

namespace Route
open PathExtension
private theorem extend_from_any_exterior_route {V:Type u} [Fintype V] {p q δ b m:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:20 ≤ b)
    (order:4*m ≤ Fintype.card V+6) (pCap:p ≤ 2*m+1) (mCap:m ≤ 12*b)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (i j:Fin (p+1)) (pLong:61 ≤ p) (long:3 ≤ q) (separated:i.val+8 ≤ j.val)
    (length:3*(j.val-i.val) ≤ p)
    (enter:G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave:G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)):Extends P := by
  by_cases ready:Extends P
  · exact ready
  · obtain ⟨r,lo,hi,R,first,last,rapart⟩:=ShortOutsideEight.shorten_eight
      G minimum (by omega) P Q long apart ready
    apply Growth.extend_from_exterior_route G minimum margin bLong order pCap mCap
      P R rapart i j pLong lo (by omega) length
    · rw [first];exact enter
    · rw [last];exact leave


end Route

namespace Components
open PathExtension TwoPathExtension
private theorem two_long_paths_extension {V:Type u} [Fintype V] {p q δ b m:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:24 ≤ b)
    (order:4*m ≤ Fintype.card V+6) (pCap:p ≤ 2*m+1) (mCap:m ≤ 12*b)
    (connected:∀S:Set V,S.ncard < 34 → (G.induce Sᶜ).Connected)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (longP:61 ≤ p) (longQ:33 ≤ q):Extends P := by
  classical
  let A:Finset V:=Finset.univ.image P.vertex
  let B:Finset V:=Finset.univ.image Q.vertex
  have sizeA:A.card=p+1 := by
    simp only [A,Finset.card_image_of_injective _ P.injective,Finset.card_univ,Fintype.card_fin]
  have sizeB:B.card=q+1 := by
    simp only [B,Finset.card_image_of_injective _ Q.injective,Finset.card_univ,Fintype.card_fin]
  obtain ⟨a,b,injectA,injectB,length,paths,valid,disjoint⟩:=
    RoutePathTransport.recruit_indexed G 34 connected A B (by omega) (by omega)
  have onP (r:Fin 34):∃i:Fin (p+1),P.vertex i=a r := by
    obtain ⟨i,_,same⟩:=Finset.mem_image.mp (valid r).1
    exact ⟨i,same⟩
  have onQ (r:Fin 34):∃i:Fin (q+1),Q.vertex i=b r := by
    obtain ⟨i,_,same⟩:=Finset.mem_image.mp (valid r).2.1
    exact ⟨i,same⟩
  let f:Fin 34 → Fin (p+1):=fun r=>Classical.choose (onP r)
  let g:Fin 34 → Fin (q+1):=fun r=>Classical.choose (onQ r)
  have realizesP (r:Fin 34):P.vertex (f r)=a r:=Classical.choose_spec (onP r)
  have realizesQ (r:Fin 34):Q.vertex (g r)=b r:=Classical.choose_spec (onQ r)
  have injF:Function.Injective f := by
    intro r s same
    apply injectA
    exact (realizesP r).symm.trans ((congrArg P.vertex same).trans (realizesP s))
  have injG:Function.Injective g := by
    intro r s same
    apply injectB
    exact (realizesQ r).symm.trans ((congrArg Q.vertex same).trans (realizesQ s))
  have start (r:Fin 34):(paths r).vertex ⟨0,by omega⟩=P.vertex (f r):=
    (valid r).2.2.1.trans (realizesP r).symm
  have finish (r:Fin 34):(paths r).vertex ⟨length r,by omega⟩=Q.vertex (g r):=
    (valid r).2.2.2.1.trans (realizesQ r).symm
  have cleanP (r:Fin 34):∀t s,(paths r).vertex t=P.vertex s → (paths r).vertex t=P.vertex (f r) := by
    intro t s same
    have member:(paths r).vertex t∈A := by
      rw [same]
      exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
    exact ((valid r).2.2.2.2.1 t member).trans (realizesP r).symm
  have cleanQ (r:Fin 34):∀t s,(paths r).vertex t=Q.vertex s → (paths r).vertex t=Q.vertex (g r) := by
    intro t s same
    have member:(paths r).vertex t∈B := by
      rw [same]
      exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
    exact ((valid r).2.2.2.2.2 t member).trans (realizesQ r).symm
  obtain ⟨i,j,separated,close,far⟩:=CoupledRoutePositions.select_two f g injF injG
  have different:i≠j := by
    intro same
    subst j
    omega
  obtain ⟨n,long,R,outside,enter,leave⟩:=CompatibleExteriorRoute.from_two_routes
    (fun _ _ e=>e.symm) P Q apart (f i) (f j) (g i) (g j) (paths i) (paths j)
    (start i) (finish i) (start j) (finish j) (cleanP i) (cleanP j) (cleanQ i) (cleanQ j)
    (disjoint i j different) far
  exact Route.extend_from_any_exterior_route G minimum margin (by omega) order pCap mCap
    P R outside (f i) (f j) longP long separated close enter leave

/-- The stated quantitative range is recruited after deletion from the
actual variable core. Every exterior component is considered. -/
private theorem components_le_two {V:Type u} [Fintype V] {p δ b m:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (large:291 ≤ m) (degreeFloor:m+44 ≤ δ)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:24 ≤ b)
    (order:4*m ≤ Fintype.card V+6) (pCap:p ≤ 2*m+1) (mCap:m ≤ 12*b)
    (connected:∀S:Set V,S.ncard < 34 → (G.induce Sᶜ).Connected)
    (P:Path G.Adj (p+1)) (long:3 ≤ p) (absent:¬Extends P):
    ∀v:Outside P,Nat.card {w:Outside P//(GraphPathComponents.outsideGraph G P).Reachable v w} ≤ 2 := by
  classical
  by_cases small:p < 75
  · exact False.elim (absent (ModeratePathComponents.short_path_extension G minimum (by omega)
      (by omega) P long small))
  apply (componentFact% Erdos556External.GraphPathComponents.matching_components)
    (GraphPathComponents.outsideGraph G P)
  intro center left right first last
  by_contra different
  have e1:G.Adj center.val left.val:=first
  have e2:G.Adj center.val right.val:=last
  have values:left.val≠right.val:=fun same=>different (Subtype.ext same)
  let initial:Path G.Adj 3:=Erdos556.IndexedPaths.ofList [left.val,center.val,right.val]
    ⟨by simp [List.nodup_cons,e1.ne',values,e2.ne],.cons e1.symm (.cons e2 (.single _))⟩ rfl
  have apartInitial:∀i j,P.vertex i≠initial.vertex j := by
    intro i j
    fin_cases j
    · exact left.property i
    · exact center.property i
    · exact right.property i
  obtain ⟨q,two,Q,apart,maximal⟩:=LongestOutsidePath.exists_longest P initial apartInitial
  let x:=Q.vertex ⟨0,by omega⟩
  have sparse:=BicycleLengthBound.contacts_sparse G P absent x (fun i=>apart i ⟨0,by omega⟩)
  have exterior:=PathMaximality.outside_endpoint_bound (fun _ _ e=>e.symm) P Q apart maximal
  change outsideContacts P x ≤ q+1 at exterior
  have split:=degree_split P x
  have lower:=minimum x
  have longQ:33 ≤ q:=by omega
  exact absent (two_long_paths_extension G minimum margin bLong order pCap mCap connected
    P Q apart (by omega) longQ)


end Components

private theorem next {V:Type u} [Fintype V] {δ b m t p:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (large:291 ≤ m)
    (orderLower:4*m+1 ≤ Fintype.card V)
    (ramp:(Fintype.card V+3)/4+b ≤ δ) (bLong:48 ≤ b) (mCap:m ≤ 12*b)
    (connected:∀S:Set V,S.ncard < 39 → (G.induce Sᶜ).Connected)
    (T:OddBase G t) (B:Bicycle T p) (pCap:p ≤ 2*m+1):
    ∃d:Nat,1 ≤ d ∧ d ≤ 2 ∧ HasLength G (p+t+1+d) := by
  classical
  by_contra absent
  have maximal:GraphBicycles.Maximal B := by
    intro d one two witness
    exact absent ⟨d,one,two,witness⟩
  let D:=T.deleted
  have few:D.ncard ≤ 5:=T.deleted_few
  have minimum':∀v:↥(Dᶜ),δ-D.ncard ≤ degree (G.induce Dᶜ).Adj v := by
    intro v
    have old:=minimum v.val
    have lost:=degree_after_deletion G D v
    omega
  have order:=complement_order D
  have absentPath:=B.nonextendible maximal
  have density:Fintype.card ↥(Dᶜ)+4*b ≤ 4*(δ-D.ncard)+15 := by omega
  have degreeFloor:m+44 ≤ δ-D.ncard := by omega
  have connected':∀S:Set ↥(Dᶜ),S.ncard < 34 → ((G.induce Dᶜ).induce Sᶜ).Connected:=
    CoupledPathComponents.connected_after_deletion G (k:=34) (allowance:=5) connected D few
  have components:=Components.components_le_two (G.induce Dᶜ) minimum' large
    degreeFloor density (by omega) (by omega) (by have h:=T.positive;omega) mCap connected'
    B.standardDeleted B.long absentPath
  have alternatives:=BicycleLengthBound.path_length_cases (G.induce Dᶜ) minimum'
    B.standardDeleted absentPath components
  have positive:=T.positive
  rcases alternatives with all|many
  · omega
  · omega


theorem cycle_or_bipartite {V:Type u} [Fintype V] {δ b m target:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (large:291 ≤ m)
    (orderLower:4*m+1 ≤ Fintype.card V)
    (ramp:(Fintype.card V+3)/4+b ≤ δ) (bLong:48 ≤ b) (mCap:m ≤ 12*b)
    (connected:∀S:Set V,S.ncard < 39 → (G.induce Sᶜ).Connected)
    (targetLower:14 ≤ target) (targetUpper:target ≤ 2*m+4):
    (∃part:V → Bool,∀x y,G.Adj x y → part x≠part y) ∨
      (labelled G).HasCycleLength (target) := by
  classical
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper|⟨t,⟨T⟩⟩
  · exact Or.inl proper
  · obtain ⟨p,short,⟨B⟩⟩:=ModerateOddSeed.short_bicycle G minimum (by omega)
      (fun S small=>connected S (by omega)) T
    let start:=p+t+1
    have initial:HasLength G start:=⟨t,p,T,⟨B⟩,rfl⟩
    have upper:start ≤ (target)+1:=by have cap:=T.small;dsimp only [start];omega
    have advance:∀k:Nat,HasLength G k → k < target →
        ∃d:Nat,1 ≤ d ∧ d ≤ 2 ∧ HasLength G (k+d) := by
      intro k witness before
      obtain ⟨t1,p1,T1,⟨B1⟩,equal⟩:=witness
      obtain ⟨d,one,two,larger⟩:=next G minimum large orderLower ramp bLong mCap connected T1 B1 (by have positive:=T1.positive;omega)
      refine ⟨d,one,two,?_⟩
      simpa only [equal] using larger
    obtain ⟨k,lower,upper,has⟩:=BicycleAdvance.reach_window advance initial upper
    obtain ⟨t1,p1,T1,⟨B1⟩,equal⟩:=has
    have pair:=BicycleCyclePair.cycles T1 B1
    have possibilities:k=target ∨ k=target+1:=by omega
    right
    rcases possibilities with same|same
    · simpa only [equal,same] using pair.2
    · have length:p1+t1=target:=by omega
      simpa only [length] using pair.1


#check cycle_or_bipartite
#print axioms cycle_or_bipartite
end Erdos556External.FlexibleBicycleCycles
