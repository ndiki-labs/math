module
import all C18ShortenBook
import all C13TriangleBook
import all Erdos556External.RootedPathByDegree
import all Erdos556External.TwoTerminalRoutes
import all C16DepartureSeven
import all C16ShortenBase
import all C16Splice
import all Erdos556External.TriangleEvenCycle116
import all ShortExteriorSplice

/-! Christian Hissibini. A terminal block with a single exceptional gate
still provides prescribed-root paths one below the degree bound. The
connector proof uses the checked RootedDenseLinkage construction. -/
namespace Erdos556External.OddOneGate
open SimpleGraph Erdos556.OddWindows RootedEndRegion RootedPathByDegree
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u

private theorem connected_of_robust {V : Type u} {G : SimpleGraph V} (robust : Robust G) :
    G.Connected := by
  let D : Set V := ∅
  let f : (G.induce Dᶜ) →g G := (Embedding.induce Dᶜ).toHom
  apply (robust D (by simp [D])).map f
  intro v
  exact ⟨⟨v,by simp [D]⟩,rfl⟩

private theorem inner_degree {V : Type u} [Fintype V] {G : SimpleGraph V} {far : V}
    (R : Region G far) (x : R.territory) (inside : x.val∈R.interior) :
    degree G.Adj x.val=degree (G.induce R.territory).Adj x := by
  classical
  let lift (y : V) (adj : G.Adj x.val y) : R.territory :=
    ⟨y,by
      rcases R.boundary x.val inside y adj with interior|gate
      · exact Set.mem_insert_of_mem _ interior
      · exact Set.mem_insert_iff.2 (Or.inl gate)⟩
  let equivalence : {y : V // G.Adj x.val y} ≃ {y : R.territory // (G.induce R.territory).Adj x y} :=
    ⟨fun y => ⟨lift y.val y.property,y.property⟩,
      fun y => ⟨y.val.val,y.property⟩,fun _ => rfl,fun _ => rfl⟩
  exact Fintype.card_congr equivalence

private theorem degree_lt_order {V : Type u} [Fintype V] (G : SimpleGraph V) (v : V) :
    degree G.Adj v<Fintype.card V := by
  classical
  rw [TwoPathExtension.degree]
  have eq : Fintype.card {w // G.Adj v w}=G.degree v := by
    rw [←card_neighborSet_eq_degree]
    exact (@Nat.card_eq_fintype_card _ _).symm.trans (@Nat.card_eq_fintype_card _ _)
  rw [eq];exact G.degree_lt_card_verts v

private theorem simplex_copy {V : Type u} {G : SimpleGraph V} {a b x y : V}
    (P : G.Walk a b) (simple : P.IsPath) (first : a=x) (last : b=y) :
    (P.copy first last).IsPath := by
  rw [Walk.isPath_def,Walk.support_copy]
  exact simple.support_nodup

private theorem connectors {V W : Type u} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (robust : Robust G) {x y : V} (different : x≠y)
    (f : W ↪ V) (ready : 2≤Fintype.card W)
    {r : Nat} (supply : ∀ u v : W,u≠v→
      ∃ p : (G.comap f).Walk u v,p.IsPath ∧ r≤p.length ∧ (f u=x → r+1≤p.length)) :
    ∃ p : G.Walk x y,p.IsPath ∧ r+1≤p.length := by
  classical
  let S : Finset V := Finset.univ.image f
  let T : Finset V := {x,y}
  have ample : 2≤S.card := by
    have card : S.card=Fintype.card W := by
      simp [S,Finset.card_image_of_injective _ f.injective]
    omega
  have two : T.card=2 := by simp [T,different]
  obtain ⟨a,b,contacts,onceA,onceB,membership,disjoint⟩ :=
    TwoTerminalRoutes.recruit G 2 (fun D few => robust D (by omega)) T S (by omega) ample
  have selected : ∃ i j : Fin 2,i≠j ∧ a i=x ∧ a j=y := by
    have first : a 0=x ∨ a 0=y := by simpa [T] using (membership 0).1
    have last : a 1=x ∨ a 1=y := by simpa [T] using (membership 1).1
    have distinct : a 0≠a 1 := fun h => (by decide : (0 : Fin 2)≠1) (onceA h)
    rcases first with x0|y0 <;> rcases last with x1|y1
    · exact False.elim (distinct (x0.trans x1.symm))
    · exact ⟨0,1,by decide,x0,y1⟩
    · exact ⟨1,0,by decide,x1,y0⟩
    · exact False.elim (distinct (y0.trans y1.symm))
  obtain ⟨i,j,ij,xAt,yAt⟩ := selected
  obtain ⟨u,_,uImage⟩ := Finset.mem_image.1 (membership i).2.1
  obtain ⟨v,_,vImage⟩ := Finset.mem_image.1 (membership j).2.1
  have distinct : u≠v := fun h =>
    ij (onceB (uImage.symm.trans ((congrArg f h).trans vImage)))
  let A := G.comap f
  obtain ⟨original,originalSimple,originalLength,bonus⟩:=supply u v distinct
  let lift : A →g G := {toFun := f,map_rel' := fun h => h}
  let body : G.Walk (f u) (f v) := original.map lift
  have bodySimple : body.IsPath :=
    (Walk.isPath_map_iff_of_injective (f := lift) f.injective).2 originalSimple
  have bodyInside {w : V} (visited : w∈body.support) : w∈S := by
    change w∈(original.map lift).support at visited
    rw [Walk.support_map,List.mem_map] at visited
    obtain ⟨z,_,rfl⟩ := visited
    exact Finset.mem_image.2 ⟨z,Finset.mem_univ _,rfl⟩
  let left : G.Walk x (f u) := (contacts i).copy xAt uImage.symm
  let right : G.Walk (f v) y := ((contacts j).copy yAt vImage.symm).reverse
  have leftSimple : left.IsPath := simplex_copy (contacts i) (membership i).2.2.1 xAt uImage.symm
  have rightSimple : right.IsPath :=
    (Walk.isPath_reverse_iff _).2 (simplex_copy (contacts j) (membership j).2.2.1 yAt vImage.symm)
  have leftSupport : left.support=(contacts i).support := Walk.support_copy _ _ _
  have rightSupport : right.support=(contacts j).support.reverse := by
    simp [right]
  have firstMeet (w : V) (leftW : w∈left.support) (innerW : w∈body.support) : w=f u := by
    rw [leftSupport] at leftW
    exact ((membership i).2.2.2.2 w leftW (bodyInside innerW)).trans uImage.symm
  let start := left.append body
  have startSimple : start.IsPath := RootedWalkJoin.append_simple left body leftSimple bodySimple firstMeet
  have lastMeet (w : V) (visit : w∈start.support) (endVisit : w∈right.support) : w=f v := by
    have rightW : w∈(contacts j).support := by simpa only [rightSupport,List.mem_reverse] using endVisit
    change w∈(left.append body).support at visit
    rw [Walk.support_append,List.mem_append] at visit
    rcases visit with onLeft|inTail
    · rw [leftSupport] at onLeft
      exact False.elim (disjoint i j ij w onLeft rightW)
    have inner : w∈body.support := List.mem_of_mem_tail inTail
    exact ((membership j).2.2.2.2 w rightW (bodyInside inner)).trans vImage.symm
  refine ⟨start.append right,RootedWalkJoin.append_simple start right startSimple rightSimple lastMeet,?_⟩
  have actual : body.length=original.length := by simp [body]
  have grow : left.length=0 → f u=x := by
    intro zero
    have eq : left.getVert 0=left.getVert left.length := by rw [zero]
    rw [Walk.getVert_zero,Walk.getVert_length] at eq
    exact eq.symm
  rw [Walk.length_append,show start.length=left.length+body.length by simp [start],actual]
  by_cases early : left.length=0
  · have := bonus (grow early);omega
  omega

private theorem sameCard {α : Type u} (left right : Fintype α) :
    @Fintype.card α left = @Fintype.card α right :=
  (@Nat.card_eq_fintype_card α left).symm.trans (@Nat.card_eq_fintype_card α right)

theorem rooted {V : Type u} [Fintype V] (G : SimpleGraph V) (robust : Robust G)
    (gate : V) {x y : V} (different : x≠y) {target : Nat}
    (minimum : ∀ v,v≠gate→target+1≤degree G.Adj v) :
    ∃ p : G.Walk x y,p.IsPath ∧ target≤p.length := by
  classical
  induction target generalizing V with
  | zero =>
    obtain ⟨p,simple⟩:=(connected_of_robust robust).exists_isPath x y
    exact ⟨p,simple,Nat.zero_le _⟩
  | succ r earlier =>
    by_cases atGate : x=gate
    · have enough := (minimum y (fun e=>different (atGate.trans e.symm))).trans_lt (degree_lt_order G y)
      exact RootedPathByDegree.rooted G robust different (by omega)
        (fun v h _=>by have := minimum v (fun e=>h (e.trans atGate.symm));omega)
    let D : Set V:={gate}
    let U := ↥(Dᶜ)
    let H := G.induce Dᶜ
    let far : U := ⟨x,atGate⟩
    have connected : H.Connected:=robust D (by simp [D])
    have stock (v : U) : r+1≤degree H.Adj v := by
      have old:=minimum v.val v.property
      have loss:=ActualCoreComponents.degree_after_deletion G D v
      change degree G.Adj v.val≤degree H.Adj v+D.ncard at loss
      rw [show D.ncard=1 by simp[D]] at loss
      omega
    have other : ∃ a : U,a≠far := by
      have high := (stock far).trans_lt (degree_lt_order H far)
      change r+1<Fintype.card U at high
      have count : ({far} : Set U).ncard<(Set.univ : Set U).ncard := by
        rw [Set.ncard_singleton,Set.ncard_univ,Nat.card_eq_fintype_card];omega
      obtain ⟨a,_,apart⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard count
      exact ⟨a,apart⟩
    obtain ⟨E⟩:=RootedEndRegion.recruit H far connected other
    let R := E.toRegion
    let J := H.induce R.territory
    let f : R.territory ↪ V := ⟨fun v=>v.val.val,fun _ _ e=>Subtype.ext (Subtype.ext e)⟩
    let b : R.territory:=⟨R.gate,Set.mem_insert _ _⟩
    have degreeJ (v : R.territory) (ne : v≠b) : r+1≤degree J.Adj v := by
      have inner := (Set.mem_insert_iff.mp v.property).resolve_left (fun e=>ne (Subtype.ext e))
      exact (stock v.val).trans_eq ((inner_degree R v inner).trans (sameCard _ _))
    obtain ⟨t,ht⟩:=R.nonempty
    let a : R.territory := ⟨t,Set.mem_insert_of_mem _ ht⟩
    have distinct : a≠b := fun h=>R.gateOut ((show t=R.gate from congrArg Subtype.val h) ▸ ht)
    have size := (degreeJ a distinct).trans_lt (degree_lt_order J a)
    apply connectors G robust different f (by omega)
    intro u v ne
    by_cases start : f u=x
    · have placed : u.val=far:=Subtype.ext start
      have ub : u=b:=Subtype.ext ((Set.mem_insert_iff.mp u.property).resolve_right
        (fun inner=>R.farOut (Eq.mp (congrArg (fun w=>w∈R.interior) placed) inner)))
      obtain ⟨w,hw,big⟩:=RootedPathByDegree.rooted J E.robust ne size
        (fun z hz _=>degreeJ z (fun e=>hz (e.trans ub.symm)))
      exact ⟨w,hw,(Nat.le_succ r).trans big,fun _=>big⟩
    obtain ⟨w,hw,big⟩:=earlier J E.robust b ne degreeJ
    exact ⟨w,hw,big,fun e=>False.elim (start e)⟩

#print axioms rooted
end Erdos556External.OddOneGate

namespace Erdos556External.OddOneGate
open SimpleGraph RootedEndRegion
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

private theorem lift {V : Type u} (G : SimpleGraph V) (S : Set V)
    (closed : ∀ x∈S,∀ y,G.Adj x y→y∈S)
    {a b} (w : G.Walk a b) (ha : a∈S) (hb : b∈S) :
    (G.induce S).Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
  induction w with
  | nil => exact ⟨.nil⟩
  | @cons a y b e w ih =>
    obtain ⟨r⟩:=ih (closed a ha y e) hb
    exact ⟨.cons (show (G.induce S).Adj ⟨a,ha⟩ ⟨y,closed a ha y e⟩ from e) r⟩

private theorem chosen {V : Type u} [Fintype V] (G : SimpleGraph V)
    (a : V) (minimum : ∀ v,5≤degree G.Adj v) :
    ∃ S : Set V, (G.induce S).Connected ∧ ∀ v,5≤degree (G.induce S).Adj v := by
  classical
  let S:={v | G.Reachable a v}
  have closed (x) (hx : x∈S) (y) (e : G.Adj x y) : y∈S :=
    Reachable.trans hx e.reachable
  have here : a∈S:=⟨.nil⟩
  let : Nonempty S:=⟨⟨a,here⟩⟩
  refine ⟨S,⟨?_⟩,?_⟩
  · intro x y
    obtain ⟨w⟩:=Reachable.trans (Reachable.symm (show G.Reachable a x.val from x.property)) y.property
    exact lift G S closed w x.property y.property
  intro v
  let f : {w // G.Adj v.val w} → {w // (G.induce S).Adj v w} :=
    fun w=>⟨⟨w.val,closed _ v.property _ w.property⟩,w.property⟩
  have inj : Function.Injective f:=fun _ _ eq=>Subtype.ext (congrArg (fun w=>w.val.val) eq)
  have count:=Fintype.card_le_of_injective f inj
  exact (minimum v.val).trans ((sameCard _ _).trans_le (count.trans_eq (sameCard _ _)))

def Safe {V : Type u} (G : SimpleGraph V) (B : Finset V) :=
  ∀ x∈B, ∀ y∈B, x≠y → ∃ w : G.Walk x y,
    w.IsPath ∧ 4≤w.length ∧ ∀ z∈w.support,z∈B

theorem support {V W : Type u} [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (f : H →g G) (inj : Function.Injective f)
    (point : W) (minimum : ∀ v,5≤degree H.Adj v) :
    ∃ B : Finset V,6≤B.card ∧ (∀ x∈B,∃ a,f a=x) ∧ Safe G B := by
  classical
  obtain ⟨S,connected,stock⟩:=chosen H point minimum
  let F:=H.induce S
  obtain ⟨far⟩:=connected.nonempty
  have other : ∃ a : S,a≠far := by
    have high := (stock far).trans_lt (degree_lt_order F far)
    have count : ({far} : Set S).ncard<(Set.univ : Set S).ncard := by
      rw [Set.ncard_singleton,Set.ncard_univ,Nat.card_eq_fintype_card];omega
    obtain ⟨a,_,apart⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard count
    exact ⟨a,apart⟩
  obtain ⟨E⟩:=RootedEndRegion.recruit F far connected other
  let R:=E.toRegion
  let J:=F.induce R.territory
  let b : R.territory:=⟨R.gate,Set.mem_insert _ _⟩
  have degreeJ (v : R.territory) (ne : v≠b) : 5≤degree J.Adj v := by
    have inner := (Set.mem_insert_iff.mp v.property).resolve_left (fun e=>ne (Subtype.ext e))
    exact (stock v.val).trans_eq ((inner_degree R v inner).trans (sameCard _ _))
  obtain ⟨t,ht⟩:=R.nonempty
  let a : R.territory := ⟨t,Set.mem_insert_of_mem _ ht⟩
  have distinct : a≠b := fun h=>R.gateOut ((show t=R.gate from congrArg Subtype.val h) ▸ ht)
  have size := (degreeJ a distinct).trans_lt (degree_lt_order J a)
  let m : J →g G := ⟨fun v=>f v.val.val,fun h=>f.map_adj h⟩
  have one : Function.Injective m := fun _ _ e=>Subtype.ext (Subtype.ext (inj e))
  let B:=Finset.univ.image m
  refine ⟨B,by simp only [B,Finset.card_image_of_injective _ one,Finset.card_univ];rw [Fintype.card_eq_nat_card] at size ⊢;omega,?_,?_⟩
  · intro x hx
    obtain ⟨v,_,h⟩:=Finset.mem_image.mp hx
    exact ⟨v.val.val,h⟩
  intro x hx y hy ne
  obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hy
  obtain ⟨q,simple,long⟩:=rooted J E.robust b (show u≠v from fun e=>ne (congrArg m e)) (target:=4) degreeJ
  refine ⟨q.map m,(Walk.isPath_map_iff_of_injective (f:=m) one).mpr simple,
    by simpa using long,?_⟩
  intro z hz
  rw [Walk.support_map] at hz
  obtain ⟨v,_,rfl⟩:=List.mem_map.mp hz
  exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩

#print axioms support
end Erdos556External.OddOneGate

namespace Erdos556External.OddFourRoutes
open Erdos556.OddWindows
open Erdos556External.PathExtension
open Erdos556External.PathRouting
universe u
set_option autoImplicit false
set_option maxHeartbeats 0

theorem between {V:Type u} {edge:V → V → Prop} {q:Nat}
    (symm:∀x y,edge x y → edge y x) (Q:Path edge (q+1))
    (a b:Fin (q+1)) (far:a.val+4 ≤ b.val ∨ b.val+4 ≤ a.val):
    ∃r:Nat,4 ≤ r ∧ ∃S:Path edge (r+1),
      S.vertex ⟨0,by omega⟩=Q.vertex a ∧
      S.vertex ⟨r,by omega⟩=Q.vertex b ∧
      ∀j,∃i,S.vertex j=Q.vertex i := by
  rcases far with forward|backward
  · let r:=b.val-a.val
    let S:=Q.window (D:=r) ⟨a.val,by have:=b.isLt;omega⟩
    refine ⟨r,by omega,S,?_,?_,?_⟩
    · change Q.vertex ⟨a.val+0,by have:=a.isLt;omega⟩=Q.vertex a
      apply congrArg Q.vertex
      apply Fin.ext
      change a.val+0=a.val
      omega
    · change Q.vertex ⟨a.val+r,by have:=b.isLt;omega⟩=Q.vertex b
      apply congrArg Q.vertex
      apply Fin.ext
      change a.val+r=b.val
      dsimp only [r]
      omega
    · intro j
      exact ⟨⟨a.val+j.val,by have:=j.isLt;have:=b.isLt;dsimp only [r] at *;omega⟩,rfl⟩
  · let r:=a.val-b.val
    let T:=Q.window (D:=r) ⟨b.val,by have:=a.isLt;omega⟩
    let S:=reversed symm T
    refine ⟨r,by omega,S,?_,?_,?_⟩
    · change Q.vertex ⟨b.val+(r-0),by have:=a.isLt;dsimp only [r];omega⟩=Q.vertex a
      apply congrArg Q.vertex
      apply Fin.ext
      change b.val+(r-0)=a.val
      dsimp only [r]
      omega
    · change Q.vertex ⟨b.val+(r-r),by have:=b.isLt;omega⟩=Q.vertex b
      apply congrArg Q.vertex
      apply Fin.ext
      change b.val+(r-r)=b.val
      omega
    · intro j
      exact ⟨⟨b.val+(r-j.val),by have:=j.isLt;have:=a.isLt;dsimp only [r] at *;omega⟩,rfl⟩

private theorem tail_outside {V:Type u} {edge:V → V → Prop} {p l:Nat}
    (P:Path edge (p+1)) (R:Path edge (l+1)) (positive:1 ≤ l) (a:Fin (p+1))
    (start:R.vertex ⟨0,by omega⟩=P.vertex a)
    (clean:∀t s,R.vertex t=P.vertex s → R.vertex t=P.vertex a):
    ∀k t,P.vertex k≠(PathRouting.tail R positive).vertex t := by
  intro k t same
  have actual:R.vertex ⟨t.val+1,by have:=t.isLt;omega⟩=P.vertex k:=same.symm
  have anchored:=clean _ k actual
  have indices:=congrArg Fin.val (R.injective (anchored.trans start.symm))
  change t.val+1=0 at indices
  omega

/-- Construct the REAL exterior route from two terminal-clean, disjoint
routes and an actual segment of Q. Route lengths one, hence tails of
length zero, are retained. Both physical attachments are produced. -/
theorem from_two_routes {V:Type u} {edge:V → V → Prop} {p q l r:Nat}
    (symm:∀x y,edge x y → edge y x)
    (P:Path edge (p+1)) (Q:Path edge (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (i j:Fin (p+1)) (x y:Fin (q+1))
    (RA:Path edge (l+1)) (RB:Path edge (r+1))
    (firstA:RA.vertex ⟨0,by omega⟩=P.vertex i) (lastA:RA.vertex ⟨l,by omega⟩=Q.vertex x)
    (firstB:RB.vertex ⟨0,by omega⟩=P.vertex j) (lastB:RB.vertex ⟨r,by omega⟩=Q.vertex y)
    (cleanPA:∀t s,RA.vertex t=P.vertex s → RA.vertex t=P.vertex i)
    (cleanPB:∀t s,RB.vertex t=P.vertex s → RB.vertex t=P.vertex j)
    (cleanQA:∀t s,RA.vertex t=Q.vertex s → RA.vertex t=Q.vertex x)
    (cleanQB:∀t s,RB.vertex t=Q.vertex s → RB.vertex t=Q.vertex y)
    (disjoint:∀s t,RA.vertex s≠RB.vertex t)
    (far:x.val+4 ≤ y.val ∨ y.val+4 ≤ x.val):
    ∃n:Nat,4 ≤ n ∧ ∃R:Path edge (n+1),
      (∀a b,P.vertex a≠R.vertex b) ∧
      edge (P.vertex i) (R.vertex ⟨0,by omega⟩) ∧
      edge (R.vertex ⟨n,by omega⟩) (P.vertex j) := by
  have posA:1 ≤ l := by
    by_contra small
    have zero:l=0:=by omega
    subst l
    exact apart i x (firstA.symm.trans lastA)
  have posB:1 ≤ r := by
    by_contra small
    have zero:r=0:=by omega
    subst r
    exact apart j y (firstB.symm.trans lastB)
  obtain ⟨s,long,S,sFirst,sLast,sSupport⟩:=between symm Q x y far
  let TA:=PathRouting.tail RA posA
  let TB:=PathRouting.tail RB posB
  let U:=reversed symm TB
  have aEnd:TA.vertex ⟨l-1,by omega⟩=Q.vertex x:=(tail_last RA posA).trans lastA
  have uFirst:U.vertex ⟨0,by omega⟩=Q.vertex y := by
    change TB.vertex ⟨r-1-0,by omega⟩=Q.vertex y
    simpa only [Nat.sub_zero] using (tail_last RB posB).trans lastB
  have uLast:U.vertex ⟨r-1,by omega⟩=RB.vertex ⟨1,by omega⟩ := by
    change RB.vertex ⟨r-1-(r-1)+1,by omega⟩=RB.vertex ⟨1,by omega⟩
    apply congrArg RB.vertex
    apply Fin.ext
    change r-1-(r-1)+1=1
    omega
  have aMeet:∀t u,TA.vertex t=S.vertex u → t.val=l-1 ∧ u.val=0 := by
    intro t u same
    obtain ⟨z,member⟩:=sSupport u
    have onQ:RA.vertex ⟨t.val+1,by have:=t.isLt;omega⟩=Q.vertex z:=same.trans member
    have anchor:TA.vertex t=Q.vertex x:=cleanQA _ z onQ
    have left:=congrArg Fin.val (TA.injective (anchor.trans aEnd.symm))
    have right:=congrArg Fin.val (S.injective (same.symm.trans (anchor.trans sFirst.symm)))
    change t.val=l-1 at left
    change u.val=0 at right
    exact ⟨left,right⟩
  have aShared:TA.vertex ⟨l-1,by omega⟩=S.vertex ⟨0,by omega⟩:=aEnd.trans sFirst.symm
  let J:=PathRouting.join TA S aShared aMeet
  have jLast:J.vertex ⟨l-1+s,by omega⟩=Q.vertex y:=(join_last TA S aShared aMeet).trans sLast
  have bMeet:∀t u,J.vertex t=U.vertex u → t.val=l-1+s ∧ u.val=0 := by
    intro t u same
    rcases join_support TA S aShared aMeet t with ⟨v,member⟩|⟨v,member⟩
    · have collision:RA.vertex ⟨v.val+1,by have:=v.isLt;omega⟩=RB.vertex ⟨r-1-u.val+1,by have:=u.isLt;omega⟩:=member.symm.trans same
      exact False.elim (disjoint _ _ collision)
    · obtain ⟨z,onQ⟩:=sSupport v
      have actual:RB.vertex ⟨r-1-u.val+1,by have:=u.isLt;omega⟩=Q.vertex z:=same.symm.trans (member.trans onQ)
      have anchor:U.vertex u=Q.vertex y:=cleanQB _ z actual
      have left:=congrArg Fin.val (J.injective ((same.trans anchor).trans jLast.symm))
      have right:=congrArg Fin.val (U.injective (anchor.trans uFirst.symm))
      change t.val=l-1+s at left
      change u.val=0 at right
      exact ⟨left,right⟩
  have bShared:J.vertex ⟨l-1+s,by omega⟩=U.vertex ⟨0,by omega⟩:=jLast.trans uFirst.symm
  let K:=PathRouting.join J U bShared bMeet
  have kFirst:K.vertex ⟨0,by omega⟩=RA.vertex ⟨1,by omega⟩:=
    (join_first J U bShared bMeet).trans ((join_first TA S aShared aMeet).trans (tail_first RA posA))
  have kLast:K.vertex ⟨l-1+s+(r-1),by omega⟩=RB.vertex ⟨1,by omega⟩:=
    (join_last J U bShared bMeet).trans uLast
  have freshA:∀a b,P.vertex a≠TA.vertex b:=tail_outside P RA posA i firstA cleanPA
  have freshB:∀a b,P.vertex a≠TB.vertex b:=tail_outside P RB posB j firstB cleanPB
  have freshU:∀a b,P.vertex a≠U.vertex b := by
    intro a b
    change P.vertex a≠TB.vertex ⟨r-1-b.val,by have:=b.isLt;omega⟩
    exact freshB a _
  have freshK:∀a b,P.vertex a≠K.vertex b := by
    intro a b same
    rcases join_support J U bShared bMeet b with ⟨t,kt⟩|⟨t,kt⟩
    · rcases join_support TA S aShared aMeet t with ⟨v,tv⟩|⟨v,tv⟩
      · exact freshA a v (same.trans (kt.trans tv))
      · obtain ⟨z,vz⟩:=sSupport v
        exact apart a z (same.trans (kt.trans (tv.trans vz)))
    · exact freshU a t (same.trans kt)
  refine ⟨l-1+s+(r-1),by omega,K,freshK,?_,?_⟩
  · rw [kFirst]
    have step:=RA.step ⟨0,by omega⟩
    rw [firstA] at step
    exact step
  · rw [kLast]
    have step:=RB.step ⟨0,by omega⟩
    rw [firstB] at step
    exact symm _ _ step

end Erdos556External.OddFourRoutes

namespace Erdos556External.C13Departure
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension OddOneGate
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

def Gap (p i j : Nat) :=
  p=3 ∧ i+3=j ∨ (4≤p ∧ p≤7 ∧ i+4=j) ∨
  (8≤p ∧ p≤9 ∧ i+5=j) ∨ (p=10 ∧ (i+4=j ∨ i+7=j))

private theorem modular (f : Fin 6 → Fin 11) (inj : Function.Injective f) :
    ∃ i j,(f i).val+4=(f j).val ∨ (f i).val+7=(f j).val := by
  let g (i : Fin 6) : Fin 11:=RamseyC9.cycleStep (f i) 4
  have unique : Function.Injective g := (OddContactPath.rotate 4).comp inj
  let S:=Finset.univ.image f
  let T:=Finset.univ.image g
  have count : S.card+T.card=12 := by
    simp [S,T,Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ unique]
  have bound:=Finset.card_le_univ (S∪T)
  rw [Fintype.card_fin] at bound
  have sum:=Finset.card_union_add_card_inter S T
  obtain ⟨v,both⟩:=Finset.card_pos.mp (by omega : 0<(S∩T).card)
  obtain ⟨i,_,hi⟩:=Finset.mem_image.mp (Finset.mem_inter.mp both).2
  obtain ⟨j,_,hj⟩:=Finset.mem_image.mp (Finset.mem_inter.mp both).1
  have eq : ((f i).val+4)%11=(f j).val := congrArg Fin.val (hi.trans hj.symm)
  by_cases small : (f i).val+4<11
  · exact ⟨i,j,Or.inl ((Nat.mod_eq_of_lt small).symm.trans eq)⟩
  exact ⟨j,i,Or.inr (by omega)⟩

def width (p : Nat) := if p=3 then 3 else if p≤7 then 4 else 5

theorem select {p : Nat} (lo : 3≤p) (hi : p≤10)
    (f : Fin (width p+1)→Fin (p+1)) (unique : Function.Injective f) :
    ∃ i j,Gap p (f i).val (f j).val := by
  by_cases full : p=10
  · subst p
    obtain ⟨i,j,h⟩:=modular f unique
    exact ⟨i,j,Or.inr (Or.inr (Or.inr ⟨rfl,h⟩))⟩
  have fits : p<2*width p := by unfold width;split_ifs <;>omega
  obtain ⟨i,j,h⟩:=C16DepartureSeven.separated fits f unique
  refine ⟨i,j,?_⟩
  unfold width at h
  unfold Gap
  split_ifs at h <;>omega

theorem route_from_safe_support {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (connected : ∀ S : Set V, S.ncard<width p+1 → (G.induce Sᶜ).Connected)
    (P : Path G.Adj (p+1)) (B : Finset V) (outside : ∀ k,P.vertex k∉B)
    (safe : Safe G B) 
    (arrive : width p+1≤B.card) (room : 3≤p)
    (roof : p≤10) :
    ∃ i j : Fin (p+1), Gap p i.val j.val ∧
      ∃ q : Nat,4≤q ∧ ∃ Q : Path G.Adj (q+1),
        (∀ a b,P.vertex a≠Q.vertex b) ∧
        G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩) ∧
        G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j) := by
  classical
  let A : Finset V := Finset.univ.image P.vertex
  have sizeA : A.card=p+1 := by
    simp only [A,Finset.card_image_of_injective _ P.injective,Finset.card_univ,Fintype.card_fin]
  let d := width p+1
  obtain ⟨a,b,injectA,injectB,length,paths,valid,disjoint⟩ :=
    RoutePathTransport.recruit_indexed G d (fun S small=>connected S (by exact small))
      A B (by rw [sizeA];unfold d width;split_ifs<;>omega) arrive
  have onP (r : Fin d) : ∃ i : Fin (p+1),P.vertex i=a r := by
    obtain ⟨i,_,same⟩ := Finset.mem_image.mp (valid r).1
    exact ⟨i,same⟩
  let f : Fin d → Fin (p+1) := fun r=>Classical.choose (onP r)
  have realizes (r : Fin d) : P.vertex (f r)=a r := Classical.choose_spec (onP r)
  have injF : Function.Injective f := by
    intro r s same
    apply injectA
    exact (realizes r).symm.trans ((congrArg P.vertex same).trans (realizes s))
  obtain ⟨i,j,gap⟩ := select room roof f injF
  have different : i≠j := by intro same;subst j;unfold Gap at gap;omega
  obtain ⟨walk,simple,qLong,inside⟩ := safe (b i) (valid i).2.1 (b j) (valid j).2.1
    (fun same=>different (injectB same))
  let q := walk.length
  let Q : Path G.Adj (q+1) := RoutePathTransport.toIndexed walk simple
  have startQ : Q.vertex ⟨0,by omega⟩=b i := walk.getVert_zero
  have endQ : Q.vertex ⟨q,by omega⟩=b j := walk.getVert_length
  have contained (t : Fin (q+1)) : Q.vertex t∈B :=
    inside _ (walk.getVert_mem_support _)
  have apart (r : Fin (p+1)) (s : Fin (q+1)) : P.vertex r≠Q.vertex s :=
    fun same=>outside r (same.symm ▸ contained s)
  have cleanP (r : Fin d) (t : Fin (length r+1)) (s : Fin (p+1))
      (same : (paths r).vertex t=P.vertex s) : (paths r).vertex t=P.vertex (f r) := by
    have member : (paths r).vertex t∈A := by
      rw [same]
      exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
    exact ((valid r).2.2.2.2.1 t member).trans (realizes r).symm
  have cleanFirst (t : Fin (length i+1)) (s : Fin (q+1))
      (same : (paths i).vertex t=Q.vertex s) : (paths i).vertex t=Q.vertex ⟨0,by omega⟩ :=
    ((valid i).2.2.2.2.2 t (same.symm ▸ contained s)).trans startQ.symm
  have cleanLast (t : Fin (length j+1)) (s : Fin (q+1))
      (same : (paths j).vertex t=Q.vertex s) : (paths j).vertex t=Q.vertex ⟨q,by omega⟩ :=
    ((valid j).2.2.2.2.2 t (same.symm ▸ contained s)).trans endQ.symm
  obtain ⟨n,routeLong,R,cross,enter,leave⟩ := OddFourRoutes.from_two_routes
    (fun _ _ edge=>edge.symm) P Q apart (f i) (f j) ⟨0,by omega⟩ ⟨q,by omega⟩
    (paths i) (paths j) ((valid i).2.2.1.trans (realizes i).symm)
    ((valid i).2.2.2.1.trans startQ.symm) ((valid j).2.2.1.trans (realizes j).symm)
    ((valid j).2.2.2.1.trans endQ.symm) (cleanP i) (cleanP j)
    cleanFirst cleanLast (disjoint i j different) (Or.inl (by simpa using qLong))
  exact ⟨f i,f j,gap,n,routeLong,R,cross,enter,leave⟩



theorem route {V : Type u} [Fintype V] {p δ : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (minimum : ∀ v,δ≤degree G.Adj v) (absent : ¬Extends P)
    (network : ∀ D : Set V,D.ncard<6 → (G.induce Dᶜ).Connected)
    (stock : 9≤δ) (long : 3≤p) (roof : p≤10) :
    (∃ i j : Fin (p+1),Gap p i.val j.val ∧
      ∃ q : Nat,4≤q ∧ ∃ Q : Path G.Adj (q+1),(∀ a b,P.vertex a≠Q.vertex b) ∧
      G.Adj (P.vertex i) (Q.vertex 0) ∧ G.Adj (Q.vertex (Fin.last q)) (P.vertex j)) ∨
    (∀ v : Outside P,Nat.card {z : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v z}≤2) := by
  classical
  rcases C38ExteriorThreshold5.high_core_or_small_components (threshold:=6)
      G minimum P (by omega) absent with ⟨⟨point⟩,high⟩|small
  · let X:=EvenExteriorThreshold.High P 6
    let H:=(GraphPathComponents.outsideGraph G P).induce X
    let f : H →g G := ⟨fun v=>v.val.val,fun h=>h⟩
    obtain ⟨B,large,members,safe⟩:=support G H f
      (fun _ _ h=>Subtype.ext (Subtype.ext h)) point high
    apply Or.inl
    apply route_from_safe_support G (fun S h=>network S (by unfold width at h;split_ifs at h<;>omega))
      P B _ safe (by unfold width;split_ifs<;>omega) long roof
    intro k member
    obtain ⟨z,same⟩:=members _ member
    exact z.val.property k same.symm
  exact Or.inr small

#print axioms route
end Erdos556External.C13Departure
namespace Erdos556External.C13Grid
set_option autoImplicit false
set_option maxHeartbeats 3000000

def distance (a b : Nat) : Nat := (a-b)+(b-a)

def clash (width a b : Nat) : Bool :=
  let d := distance (a%width) (b%width)
  let r := distance (a/width) (b/width)
  decide ((0<d ∨ r=0) ∧ d≤3*r+1 ∧ 3*r+2≤d+(13-width))

inductive Certificate where
  | cover (groups : List (List Nat))
  | split (pivot : Nat) (accepted rejected : Certificate)

def withPivot (width pivot : Nat) (vertices : List Nat) : List Nat :=
  vertices.filter fun v=> !(clash width pivot v)

def withoutPivot (pivot : Nat) (vertices : List Nat) : List Nat :=
  vertices.filter fun v=> v != pivot

def verify (width limit : Nat) (vertices : List Nat) : Certificate → Bool
  | .cover groups =>
    decide (groups.length≤limit) &&
      vertices.all (fun v=>groups.any (fun group=>group.contains v)) &&
      groups.all (fun group=>group.all (fun a=>group.all (fun b=>clash width a b)))
  | .split pivot accepted rejected =>
    decide (0<limit) &&
      verify width (limit-1) (withPivot width pivot vertices) accepted &&
      verify width limit (withoutPivot pivot vertices) rejected

def Independent (width : Nat) (vertices : Finset Nat) : Prop :=
  ∀ a∈vertices, ∀ b∈vertices, clash width a b=true → a=b

theorem sound {width limit : Nat} {vertices : List Nat} {certificate : Certificate}
    (valid : verify width limit vertices certificate=true) (S : Finset Nat)
    (subset : ∀ v∈S,v∈vertices) (independent : Independent width S) : S.card≤limit := by
  classical
  induction certificate generalizing limit vertices S with
  | cover groups =>
    simp only [verify,Bool.and_eq_true_iff] at valid
    rcases valid with ⟨⟨budget,covering⟩,conflicts⟩
    have covered (v : S) : ∃ i : Fin groups.length, v.val∈groups[i.val] := by
      have any := List.all_eq_true.mp covering v.val (subset v.val v.property)
      obtain ⟨group,inGroups,member⟩ := List.any_eq_true.mp any
      obtain ⟨index,bound,eq⟩ := List.mem_iff_getElem.mp inGroups
      exact ⟨⟨index,bound⟩,eq.symm ▸ (List.contains_iff_mem.mp member)⟩
    let index (v : S) := Classical.choose (covered v)
    have injective : Function.Injective index := by
      intro a b same
      have left := Classical.choose_spec (covered a)
      have right := Classical.choose_spec (covered b)
      change a.val∈groups[(index a).val] at left
      change b.val∈groups[(index b).val] at right
      simp only [same] at left
      have groupIn := List.getElem_mem (l := groups) (n := (index b).val) (index b).isLt
      have ledger := List.all_eq_true.mp conflicts _ groupIn
      exact Subtype.ext (independent a.val a.property b.val b.property
        (List.all_eq_true.mp (List.all_eq_true.mp ledger _ left) _ right))
    have count := Fintype.card_le_of_injective index injective
    rw [Fintype.card_coe,Fintype.card_fin] at count
    exact count.trans (of_decide_eq_true budget)
  | split pivot included excluded includeSound excludeSound =>
    simp only [verify,Bool.and_eq_true_iff] at valid
    rcases valid with ⟨⟨positive,includeOK⟩,excludeOK⟩
    by_cases present : pivot∈S
    · have includedSubset (v : Nat) (member : v∈S.erase pivot) :
          v∈withPivot width pivot vertices := by
        obtain ⟨other,inS⟩ := Finset.mem_erase.mp member
        apply List.mem_filter.mpr
        refine ⟨subset v inS,?_⟩
        cases clashEq : clash width pivot v with
        | false => rfl
        | true => exact (other (independent _ present _ inS clashEq).symm).elim
      have reduced : Independent width (S.erase pivot) :=
        fun a ha b hb=>independent a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
      have bound := includeSound includeOK (S.erase pivot) includedSubset reduced
      rw [Finset.card_erase_of_mem present] at bound
      have nonempty : 0<S.card := Finset.card_pos.mpr ⟨pivot,present⟩
      have room : 0<limit := of_decide_eq_true positive
      omega
    · apply excludeSound excludeOK S _ independent
      intro v inS
      apply List.mem_filter.mpr
      refine ⟨subset v inS,?_⟩
      have different : v≠pivot := fun eq=>present (eq ▸ inS)
      simpa using different



private def grid4 : Certificate := (.cover [[0, 5, 14, 15], [1, 4, 10, 11], [2, 3, 9, 12], [6, 7, 8, 13]])
theorem grid_ok4 : verify 4 5 (List.range 16) grid4=true := by decide +kernel
private def grid5 : Certificate := (.cover [[1, 2, 8, 9, 10], [5, 13, 14, 16, 17], [0, 11, 12, 18, 19], [3, 4, 6, 7, 15]])
theorem grid_ok5 : verify 5 6 (List.range 20) grid5=true := by decide +kernel
private def grid6 : Certificate := (.cover [[5, 8, 9, 16, 18, 19], [3, 4, 6, 7, 14], [0, 1, 10, 15, 23], [2, 12, 13], [11, 20, 21], [17, 22]])
theorem grid_ok6 : verify 6 7 (List.range 24) grid6=true := by decide +kernel
private def grid7 : Certificate := (.cover [[0, 8, 9, 17, 18, 26, 27], [1, 2, 10, 11, 19, 20], [3, 4, 7, 15], [13, 16, 24, 25], [5, 6, 21], [12, 22, 23], [14]])
theorem grid_ok7 : verify 7 8 (List.range 28) grid7=true := by decide +kernel
private def grid8 : Certificate := (.cover [[4, 5, 10, 11, 16, 17], [6, 7, 12, 13, 18, 19, 24], [14, 15, 20, 21, 25, 26], [22, 23, 27, 28], [8, 9, 29, 30], [2, 3], [0, 1, 31]])
theorem grid_ok8 : verify 8 9 (List.range 32) grid8=true := by decide +kernel
private def grid9 : Certificate := (.cover [[7, 8, 14, 15, 20, 21, 27], [16, 17, 22, 23, 28, 29], [18, 19, 30, 31], [5, 6, 12, 13], [3, 4, 9, 10], [1, 2, 25, 26], [32, 33], [0, 11, 24, 34, 35]])
theorem grid_ok9 : verify 9 10 (List.range 36) grid9=true := by decide +kernel
private def grid10 : Certificate := (.cover [[9, 16, 17, 23, 24, 30, 31], [7, 8, 14, 15, 21, 22], [2, 3, 28, 29], [10, 35, 36], [11, 12, 25, 37, 38], [4, 5, 18], [6, 13, 20], [19, 26, 32, 33], [27, 34], [0, 1, 39]])
theorem grid_ok10 : verify 10 11 (List.range 40) grid10=true := by decide +kernel
private def grid11 : Certificate := (.cover [[8, 16, 23, 24], [31, 38, 39], [1, 2, 30], [9, 10, 17, 25, 33], [21, 29, 36, 37], [7, 14, 15, 22], [0, 28, 42, 43], [5, 6, 20], [19, 27, 34, 35], [12, 13, 41], [11, 26, 40], [3, 4, 18, 32]])
theorem grid_ok11 : verify 11 12 (List.range 44) grid11=true := by decide +kernel
end Erdos556External.C13Grid

namespace Erdos556External.C13Contact

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open C13Grid
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

private def reversePath {V : Type u} {q : Nat} (G : SimpleGraph V)
    (Q : Path G.Adj (q+1)) : Path G.Adj (q+1) where
  vertex i := Q.vertex ⟨q-i.val,by omega⟩
  injective := by
    intro i j same
    have values := congrArg Fin.val (Q.injective same)
    apply Fin.ext
    have hb := j.isLt
    have ha := i.isLt
    change q-i.val=q-j.val at values
    omega
  step i := by
    have bound := i.isLt
    have edge := (Q.step ⟨q-i.val-1,by omega⟩).symm
    change G.Adj (Q.vertex ⟨q-i.val,_⟩) (Q.vertex ⟨q-(i.val+1),_⟩)
    convert edge using 2
    apply Fin.ext; simp; omega

private theorem use_segment {V : Type u} {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    {a b : Fin (p+1)} {i j : Fin (q+1)} (before : a.val<b.val) (order : i.val≤j.val)
    (room : b.val<a.val+(j.val-i.val+2)) (limit : a.val+(j.val-i.val+2)≤b.val+(12-p))
    (one : G.Adj (P.vertex a) (Q.vertex i)) (two : G.Adj (P.vertex b) (Q.vertex j)) :
    ShortExteriorSplice.ExtendsBy P (12-p) := by
  let R := Q.window (D:=j.val-i.val) ⟨i.val,by omega⟩
  have fresh (u v) : P.vertex u≠R.vertex v := apart u _
  apply C16Splice.insert G P R fresh a b before room limit
  · exact one
  have last : R.vertex (Fin.last (j.val-i.val))=Q.vertex j := by
    dsimp [R,Path.window]
    congr 1
    apply Fin.ext
    simp
    omega
  rw [last]
  exact two.symm

theorem from_independence {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬ShortExteriorSplice.ExtendsBy P (12-p)) (long : 9≤q)
    (capacity : ∀ S : Finset Nat, (∀ v∈S,v<4*(p+1)) →
      Independent (p+1) S → S.card≤p+2) :
    (∑ r : Fin 4,contacts P (Q.vertex ⟨3*r.val,by have := r.isLt;omega⟩))≤p+2 := by
  classical
  let row (r : Fin 4) : Fin (q+1) := ⟨3*r.val,by have := r.isLt;omega⟩
  let C := {x : Fin 4×Fin (p+1) // G.Adj (Q.vertex (row x.1)) (P.vertex x.2)}
  let code (x : C) := x.val.1.val*(p+1)+x.val.2.val
  have col (x : C) : code x%(p+1)=x.val.2.val := by
    simp [code,Nat.mod_eq_of_lt x.val.2.isLt]
  have level (x : C) : code x/(p+1)=x.val.1.val := by
    change (x.val.1.val*(p+1)+x.val.2.val)/(p+1)=x.val.1.val
    rw [Nat.mul_comm x.val.1.val,Nat.mul_add_div (by omega : 0<p+1),
      Nat.div_eq_of_lt x.val.2.isLt, Nat.add_zero]
  have code_once : Function.Injective code := by
    intro x y same
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · simpa only [level] using congrArg (fun n=>n/(p+1)) same
    simpa only [col] using congrArg (fun n=>n%(p+1)) same
  have code_bound (x : C) : code x<4*(p+1) := by
    have first : x.val.1.val+1≤4 := x.val.1.isLt
    have room := Nat.mul_le_mul_right (p+1) first
    rw [Nat.add_mul,Nat.one_mul] at room
    have limit := x.val.2.isLt
    dsimp [code]
    omega
  have impossible (x y : C) (before : x.val.2.val<y.val.2.val)
      (hit : clash (p+1) (code x) (code y)=true) : False := by
    unfold clash at hit
    simp only [col,level] at hit
    have payment := of_decide_eq_true hit
    change (_ ∨ _) ∧ _ ∧ _ at payment
    by_cases ordered : x.val.1.val≤y.val.1.val
    · exact absent (use_segment G P Q apart before
        (show (row x.val.1).val≤(row y.val.1).val by dsimp [row];omega)
        (by dsimp [row];unfold distance at payment;omega)
        (by dsimp [row];unfold distance at payment;omega) x.property.symm y.property.symm)
    let R := reversePath G Q
    let rev (a : Fin 4) : Fin (q+1) := ⟨q-(row a).val,by omega⟩
    have fresh (i j) : P.vertex i≠R.vertex j := apart i _
    have atRev (a : Fin 4) : R.vertex (rev a)=Q.vertex (row a) := by
      dsimp [R,reversePath,rev]
      congr 1
      apply Fin.ext
      change q-(q-(row a).val)=(row a).val
      have h := (row a).isLt
      omega
    exact absent (use_segment G P R fresh before
      (show (rev x.val.1).val≤(rev y.val.1).val by dsimp [rev,row];omega)
      (by dsimp [rev,row];unfold distance at payment;omega)
      (by dsimp [rev,row];unfold distance at payment;omega)
      (by rw [atRev];exact x.property.symm) (by rw [atRev];exact y.property.symm))
  let S := (Finset.univ : Finset C).image code
  have independent : Independent (p+1) S := by
    intro a inA b inB hit
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp inA
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp inB
    rcases lt_trichotomy x.val.2.val y.val.2.val with before|columns|after
    · exact (impossible x y before hit).elim
    · unfold clash at hit
      simp only [col,level,columns] at hit
      have eq := of_decide_eq_true hit
      have rows : x.val.1.val=y.val.1.val := by unfold distance at eq;omega
      apply congrArg code
      exact Subtype.ext (Prod.ext (Fin.ext rows) (Fin.ext columns))
    have reverse : clash (p+1) (code y) (code x)=true := by
      unfold clash distance at *
      simpa only [Nat.add_comm] using hit
    exact (impossible y x after reverse).elim
  have count := capacity S (by intro a ha;obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha;exact code_bound x) independent
  have support : S.card=Fintype.card C := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ code_once,Finset.card_univ]
  rw [support] at count
  let split : C ≃ (Σ r : Fin 4,{i : Fin (p+1) // G.Adj (Q.vertex (row r)) (P.vertex i)}) :=
    ⟨fun x=>⟨x.val.1,⟨x.val.2,x.property⟩⟩,fun x=>⟨(x.1,x.2.val),x.2.property⟩,
      by rintro ⟨⟨a,b⟩,h⟩;rfl,by rintro ⟨a,b,h⟩;rfl⟩
  rw [Fintype.card_congr split,Fintype.card_sigma] at count
  exact count


theorem selected {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (wide : 9≤q)
    (low : 3≤p) (roof : p≤10) (stuck : ¬ShortExteriorSplice.ExtendsBy P (12-p)) :
    (∑ r : Fin 4,contacts P (Q.vertex ⟨3*r.val,by have := r.isLt;omega⟩))≤p+2 := by
  apply from_independence G P Q apart stuck wide
  intro S bound ind
  rcases (show p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sound grid_ok4 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  · exact sound grid_ok5 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  · exact sound grid_ok6 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  · exact sound grid_ok7 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  · exact sound grid_ok8 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  · exact sound grid_ok9 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  · exact sound grid_ok10 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  · exact sound grid_ok11 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind

#print axioms selected
end Erdos556External.C13Contact
namespace Erdos556External.C13Min
open SimpleGraph Erdos556.OddWindows PathExtension
open PathDoubleSweep (contacts)
open TwoPathExtension
open ThreeSegmentFan (Exterior)
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 2000000

def Shortest {V : Type u} {p q : Nat} {G : SimpleGraph V}
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) :=
  ∀ r,4≤r → r<q → ∀ R : Path G.Adj (r+1),
    R.vertex 0=Q.vertex 0 → R.vertex (Fin.last r)=Q.vertex (Fin.last q) →
    (∀ a b,P.vertex a≠R.vertex b) → False

theorem cap {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimumDegree : ∀v,δ≤degree G.Adj v)
    (margin : Fintype.card V≤4*δ+1) (pLong : 3≤p) (roof : p≤10)
    (P : Path G.Adj (p+1)) (T : Path G.Adj (q+1))
    (noP : ∀i j,P.vertex i≠T.vertex j)
    (stuck : ¬ShortExteriorSplice.ExtendsBy P (12-p)) (minimal : Shortest P T) : q≤11 := by
  classical
  by_contra! wide
  let pick:Fin 4 → Fin (q+1):=fun a=>⟨3*a.val,by have h:=a.isLt;omega⟩
  let CP:Fin 4 → Nat:=fun r=>contacts P (T.vertex (pick r))
  let CQ:Fin 4 → Nat:=fun r=>contacts T (T.vertex (pick r))
  let lifted:=liftOutside P T noP
  let Z:=Exterior P T noP
  let W:Fin 4 → Outside P:=fun r=>⟨T.vertex (pick r),fun i=>noP i _⟩
  let CZ:Fin 4 → Nat:=fun r=>outsideContacts lifted (W r)
  have pBound : (∑ r : Fin 4,CP r)≤p+2 := C13Contact.selected G P T noP (by omega) pLong roof stuck
  have band (i j : Fin (q+1)) (edge : G.Adj (T.vertex i) (T.vertex j)) :
      j.val ≤ i.val+1 ∨ q+i.val≤j.val+2 := by
    by_contra! denied
    obtain ⟨r,len,_,sh,R,first,last,mem⟩:=PathSegmentSplice.chord_shortcut T i j
      (by omega) (by omega) edge
    apply minimal r (by omega) sh R first last
    intro a b h
    obtain ⟨k,hk⟩:=mem b
    exact noP a k (h.trans hk)
  have qEach (r : Fin 4) : CQ r≤(if r=0 then 4 else 2) := by
    let i:=pick r
    let A := {j : Fin (q+1) // G.Adj (T.vertex i) (T.vertex j)}
    have options (j : A) : j.val.val+1=i.val ∨ i.val+1=j.val.val ∨
        r=0 ∧ (j.val.val=q ∨ j.val.val=q-1 ∨ j.val.val=q-2) := by
      have f:=band i j.val j.property
      have b:=band j.val i j.property.symm
      have ne : i.val≠j.val.val := by
        intro e
        exact G.ne_of_adj j.property (congrArg T.vertex (Fin.ext e))
      have eq : i.val=3*r.val:=rfl
      have upper:=r.isLt
      have hx:=j.val.isLt
      omega
    let label (j : A) : Fin (if r=0 then 4 else 2) :=
      ⟨if j.val.val+1=i.val then 0 else if i.val+1=j.val.val then 1 else
        if j.val.val=q then 0 else if j.val.val=q-1 then 2 else 3,by
        have := options j
        split_ifs<;>omega⟩
    have injective : Function.Injective label := by
      intro a b same
      have e:=congrArg Fin.val same
      have eq : i.val=3*r.val:=rfl
      have l:=options a
      have h:=options b
      apply Subtype.ext
      apply Fin.ext
      dsimp only [label] at e
      split_ifs at e <;>omega
    exact (Fintype.card_le_of_injective label injective).trans_eq (Fintype.card_fin _)
  have split (r:Fin 4):δ ≤ CP r+CQ r+CZ r := by
    have lower:=minimumDegree (T.vertex (pick r))
    have equality:=ShortWindowDetours.two_path_degree_split G P T noP (W r)
    change TwoPathExtension.degree G.Adj (T.vertex (pick r))=CP r+CQ r+CZ r at equality
    omega
  have physicalOrder:Fintype.card V=p+q+2+Fintype.card Z := by
    have first:=TwoPathExtension.card_outside P
    have second:=TwoPathExtension.card_outside lifted
    simp only [Fintype.card_eq_nat_card] at first second ⊢
    change Nat.card (Outside P)=q+1+Nat.card Z at second
    omega
  let row (r : Fin 4) (z : Z) : Prop := G.Adj (T.vertex (pick r)) z.val.val
  let S (r : Fin 4) : Finset Z := Finset.univ.filter (row r)
  have edgeAt {r : Fin 4} {z : Z} (member : z∈S r) : row r z := (Finset.mem_filter.mp member).2
  have dis (a b : Fin 4) (order : a.val<b.val) : Disjoint (S a) (S b) := by
    apply Finset.disjoint_left.mpr
    intro z ha hb
    have offT : ∀ j,T.vertex j≠z.val.val := by
      intro j same
      exact z.property j (Subtype.ext same)
    have aa := a.isLt
    have bb := b.isLt
    obtain ⟨r,len,_,sh,R,start,finish,support⟩ := PathSegmentSplice.fresh_shortcut T (pick a) (pick b)
      (by dsimp only [pick];omega) (by dsimp only [pick];omega) z.val.val offT (edgeAt ha) (edgeAt hb).symm
    apply minimal r (by dsimp only [pick] at len;omega) sh R start finish
    intro i t
    rcases support t with ⟨j,same⟩ | same
    · rw [same];exact noP i j
    · rw [same];exact z.val.property i
  have pair : (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint S := by
    intro a _ b _ h
    rcases lt_or_gt_of_ne (show a.val≠b.val from fun e=>h (Fin.ext e)) with lt|gt
    · exact dis _ _ lt
    exact (dis _ _ gt).symm
  have counted (r : Fin 4) : CZ r=(S r).card := by
    have carried := ShortWindowDetours.exterior_contacts G P T noP (W r)
    change CZ r=Nat.card {z : Z // row r z} at carried
    exact carried.trans (Nat.card_eq_fintype_card.trans ((fanFact% Erdos556External.TwoPathExtension.filter_card) (row r)))
  have zBound : (∑ r : Fin 4,CZ r)≤Fintype.card Z := by
    simp only [counted]
    rw [←Finset.card_biUnion pair]
    exact Finset.card_le_univ _
  have enum : (Finset.univ : Finset (Fin 4))={0,1,2,3}:=by decide
  have h0:=split 0
  have h1:=split 1
  have h2:=split 2
  have h3:=split 3
  have q0:=qEach 0
  have q1:=qEach 1
  have q2:=qEach 2
  have q3:=qEach 3
  norm_num [enum] at pBound zBound q0 q1 q2 q3
  omega

theorem shorten {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀v,δ≤degree G.Adj v)
    (margin : Fintype.card V≤4*δ+1) (pLong : 3≤p) (roof : p≤10)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀i j,P.vertex i≠Q.vertex j)
    (stuck : ¬ShortExteriorSplice.ExtendsBy P (12-p)) (long : 4≤q) :
    ∃ r,4≤r ∧ r≤11 ∧ ∃ R : Path G.Adj (r+1), R.vertex 0=Q.vertex 0 ∧
      R.vertex (Fin.last r)=Q.vertex (Fin.last q) ∧ (∀ a b,P.vertex a≠R.vertex b) ∧ Shortest P R := by
  classical
  let permits (r : Nat) := 4≤r ∧ ∃ R : Path G.Adj (r+1), R.vertex 0=Q.vertex 0 ∧
      R.vertex (Fin.last r)=Q.vertex (Fin.last q) ∧ (∀ a b,P.vertex a≠R.vertex b)
  have start : ∃ r,permits r:=⟨q,long,Q,rfl,rfl,apart⟩
  obtain ⟨low,T,first,last,free⟩:=Nat.find_spec start
  have minimal : Shortest P T := by
    intro r lo sh R head tail clean
    exact Nat.find_min start sh ⟨lo,R,head.trans first,tail.trans last,clean⟩
  exact ⟨_,low,cap G minimum margin pLong roof P T free stuck minimal,T,first,last,free,minimal⟩

#print axioms shorten
end Erdos556External.C13Min
namespace Erdos556External.C13ThetaTrace
open GraphBicycles ActualOddBase SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 1700000

def arc (m i j : Nat) : Bool := m.testBit (25*i+j)
def pair (i j : Nat) : Nat := (1 <<< (25*i+j)) ||| (1 <<< (25*j+i))
def digit (code i : Nat) := (code >>> (5*i)) &&& 31

def trace (m cap code k taken : Nat) : Bool :=
  let v := digit code k
  decide (v<cap) && !taken.testBit v &&
  match k with
  | 0 => true
  | k+1 => arc m (digit code k) (digit code (k+1)) &&
      trace m cap code k (taken ||| (1 <<< (digit code (k+1))))

def valid (p q m cap code : Nat) : Bool :=
  let c := code/32
  if code%32=9 then
    trace m cap c 12 0 && arc m (digit c 12) (digit c 0)
  else if 10≤code%32 then
    let d := code%32-6
    decide (4≤d ∧ d<q) && (digit c 0==p+1) && (digit c d==p+q+1) && trace m cap c d 0 &&
      decide (∀ t : Fin (d+1),p<digit c t.val ∧ digit c t.val≠p+q+2)
  else
    let d := p+1+code%32
    decide (d≤12) && (digit c 0==0) && (digit c d==p) && trace m cap c d 0 &&
      decide (∀ t : Fin (d+1),digit c t.val≠p+q+2)

theorem trace_sound {m cap code k taken : Nat} (cert : trace m cap code k taken=true) :
    (∀ i≤k,digit code i<cap ∧ taken.testBit (digit code i)=false) ∧
    (∀ i j,i<j→j≤k→digit code i≠digit code j) ∧
    (∀ i<k,arc m (digit code i) (digit code (i+1))=true) := by
  induction k generalizing taken with
  | zero =>
    simp only [trace,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at cert
    refine ⟨?_,fun _ _ lt le=>by omega,fun _ lt=>by omega⟩
    intro i hi
    rw [show i=0 by omega]
    exact cert.1
  | succ k ih =>
    simp only [trace,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at cert
    obtain ⟨latest,step,prior⟩ := cert
    obtain ⟨seen,diff,edges⟩ := ih prior
    have prev (i : Nat) (hi : i≤k) : taken.testBit (digit code i)=false ∧
        digit code i≠digit code (k+1) := by
      have free := (seen i hi).2
      rw [Nat.testBit_or,Bool.or_eq_false_iff] at free
      refine ⟨free.1,?_⟩
      intro eq
      have wrong := free.2
      rw [eq] at wrong
      simp [Nat.testBit_shiftLeft] at wrong
    refine ⟨?_,?_,?_⟩
    · intro i hi
      by_cases endp : i=k+1
      · rw [endp]
        exact latest
      exact ⟨(seen i (by omega)).1,(prev i (by omega)).1⟩
    · intro i j h le
      by_cases last : j=k+1
      · rw [last]
        exact (prev _ (by omega)).2
      exact diff _ _ h (by omega)
    intro i lt
    by_cases last : i=k
    · rw [last]
      exact step
    exact edges _ (by omega)

def Sound {V : Type} (G : SimpleGraph V) (v : Nat→V) (cap m : Nat) : Prop :=
  ∀ i j,i<cap→j<cap→arc m i j=true→G.Adj (v i) (v j)

theorem add {V : Type} {G : SimpleGraph V} {v : Nat→V} {cap m a b : Nat}
    (sound : Sound G v cap m) (hi : b<25) (lo : a<25) (size : cap≤25)
    (hit : G.Adj (v a) (v b)) : Sound G v cap (m ||| pair a b) := by
  intro i j short small edge
  unfold arc pair at edge
  rw [Nat.testBit_or,Bool.or_eq_true_iff,Nat.testBit_or,Bool.or_eq_true_iff] at edge
  rcases edge with edge|edge|edge
  · exact sound _ _ short small edge
  · have eq : 25*i+j=25*a+b := by
      simp [Nat.testBit_shiftLeft,Nat.testBit_one_eq_true_iff_self_eq_zero] at edge
      omega
    rwa [show i=a by omega,show j=b by omega]
  have eq : 25*i+j=25*b+a := by
    simp [Nat.testBit_shiftLeft,Nat.testBit_one_eq_true_iff_self_eq_zero] at edge
    omega
  rw [show i=b by omega,show j=a by omega]
  exact hit.symm

private theorem traced {V : Type} {G : SimpleGraph V} {v : Nat→V} {d cap m c : Nat}
    (inj : ∀ i j,i<cap→j<cap→v i=v j→i=j) (sound : Sound G v cap m)
    (good : trace m cap c d 0=true) :
    ∃ R : Path G.Adj (d+1),∀ i,R.vertex i=v (digit c i.val) := by
  obtain ⟨low,diff,edges⟩:=trace_sound good
  let tag (i : Fin (d+1)):=digit c i.val
  have small (i : Fin (d+1)) : tag i<cap := (low i.val (by omega)).1
  have unique : Function.Injective (fun i=>v (tag i)) := by
    intro i j eq
    have same:=inj _ _ (small i) (small j) eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (diff _ _ h (by omega) same).elim
    · exact h
    exact (diff _ _ h (by omega) same.symm).elim
  exact ⟨⟨fun i=>v (tag i),unique,fun i=>sound _ _ (small i.castSucc) (small i.succ)
    (edges i.val i.isLt)⟩,fun _=>rfl⟩

def Blocked {V : Type} [Fintype V] (G : SimpleGraph V) (p q : Nat) (v : Nat→V) :=
  (¬(labelled G).HasCycleLength 13) ∧
  (∀ d,p<d→d≤12→∀ R : Path G.Adj (d+1),
    R.vertex 0=v 0 → R.vertex (Fin.last d)=v p → (∀ i,R.vertex i≠v (p+q+2)) → False) ∧
  (∀ d,4≤d→d<q→∀ R : Path G.Adj (d+1),
    R.vertex 0=v (p+1) → R.vertex (Fin.last d)=v (p+q+1) →
    (∀ i,R.vertex i≠v (p+q+2)) → (∀ i : Fin (p+1),∀ j,v i.val≠R.vertex j) → False)

theorem contradiction {V : Type} [Fintype V] {G : SimpleGraph V} {v : Nat→V} {p q cap m code : Nat}
    (blocked : Blocked G p q v) (size : p+q+3≤cap)
    (inj : ∀ i j,i<cap→j<cap→v i=v j→i=j)
    (sound : Sound G v cap m) (legal : valid p q m cap code=true) : False := by
  let c := code/32
  unfold valid at legal
  dsimp only at legal
  split at legal
  · simp only [Bool.and_eq_true] at legal
    obtain ⟨checked,closing⟩ := legal
    obtain ⟨low,diff,edges⟩ := trace_sound checked
    let y (i : Fin 13) := v (digit c i.val)
    have small (i : Fin 13) : digit c i.val<cap := (low i.val (by omega)).1
    have once : Function.Injective y := by
      intro i j equal
      have same := inj _ _ (small i) (small j) equal
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with h|h|h
      · exact (diff _ _ h (by omega) same).elim
      · exact h
      exact (diff _ _ h (by omega) same.symm).elim
    have step (i : Fin 12) : G.Adj (y i.castSucc) (y i.succ) :=
      sound _ _ (small i.castSucc) (small i.succ) (edges i.val i.isLt)
    have finish : G.Adj (y 12) (y 0) := sound _ _ (small 12) (small 0) closing
    let e := Fintype.equivFin V
    apply blocked.1
    refine ⟨fun i=>e (y i),e.injective.comp once,?_⟩
    intro i
    have trueStep (a b : Fin 13) (adjacent : G.Adj (y a) (y b)) : (labelled G).Adj (e (y a)) (e (y b)) := by
      change G.Adj (e.symm (e (y a))) (e.symm (e (y b)))
      rwa [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    fin_cases i
    · exact trueStep 0 1 (step 0)
    · exact trueStep 1 2 (step 1)
    · exact trueStep 2 3 (step 2)
    · exact trueStep 3 4 (step 3)
    · exact trueStep 4 5 (step 4)
    · exact trueStep 5 6 (step 5)
    · exact trueStep 6 7 (step 6)
    · exact trueStep 7 8 (step 7)
    · exact trueStep 8 9 (step 8)
    · exact trueStep 9 10 (step 9)
    · exact trueStep 10 11 (step 10)
    · exact trueStep 11 12 (step 11)
    exact trueStep 12 0 finish
  split at legal
  · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at legal
    obtain ⟨⟨⟨⟨⟨lo,hi⟩,l⟩,r⟩,checked⟩,safe⟩ := legal
    obtain ⟨R,eq⟩:=traced inj sound checked
    have small := (trace_sound checked).1
    apply blocked.2.2 _ lo hi R
    · exact (eq 0).trans (congrArg v l)
    · exact (eq (Fin.last _)).trans (congrArg v r)
    · intro i h
      exact (safe i).2 (inj _ _ (small i.val (by omega)).1 (by omega) ((eq i).symm.trans h))
    intro i j h
    have bad := inj _ _ (show i.val<cap by omega) (small j.val (by omega)).1 (h.trans (eq j))
    have large := (safe j).1
    omega
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at legal
  obtain ⟨⟨⟨⟨bound,l⟩,r⟩,checked⟩,safe⟩ := legal
  obtain ⟨R,eq⟩:=traced inj sound checked
  have small := (trace_sound checked).1
  apply blocked.2.1 _ (by omega) bound R
  · exact (eq 0).trans (congrArg v l)
  · exact (eq (Fin.last _)).trans (congrArg v r)
  intro i h
  exact safe i (inj _ _ (small i.val (by omega)).1 (by omega) ((eq i).symm.trans h))

#print axioms contradiction
end Erdos556External.C13ThetaTrace
namespace Erdos556External.C13ThetaCount
open GraphBicycles ActualOddBase SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open C13ThetaTrace
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {n : Nat}
def Deny {V : Type} (G : SimpleGraph V) (v : Nat→V) (n m : Nat) : Prop :=
  Sound G v n m → False
def Far (n : Nat) {V : Type} (v : Nat→V) (x : V) : Prop := ∀ i : Fin n,v i.val≠x

private theorem count {V : Type} [Fintype V] (v : Nat→V)
    (inj : ∀ i j,i<n→j<n→v i=v j→i=j) :
    Fintype.card {x : V // Far n v x}+n≤Fintype.card V := by
  classical
  let Z := {x : V // Far n v x}
  let send : Z ⊕ Fin n → V := Sum.elim Subtype.val (fun i=>v i.val)
  have once : Function.Injective send := by
    intro a b eq
    rcases a with x|i <;> rcases b with y|j
    · exact congrArg Sum.inl (Subtype.ext eq)
    · exact (x.property j eq.symm).elim
    · exact (y.property i eq).elim
    exact congrArg Sum.inr (Fin.ext (inj _ _ i.isLt j.isLt eq))
  have bound := Fintype.card_le_of_injective send once
  rwa [Fintype.card_sum,Fintype.card_fin] at bound


theorem total {V : Type} [Fintype V] {k δ cap : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (v : Nat→V)
    (inj : ∀ i j,i<n→j<n→v i=v j→i=j)
    (r : Fin k→Fin n) (cost : cap+Fintype.card V<k*δ+n)
    (label : Fin k→Fin n→Nat)
    (range : ∀ (i : Fin k) (j : Fin n),G.Adj (v (r i).val) (v j.val)→label i j < cap)
    (unique : ∀ (i : Fin k) (j : Fin n) (a : Fin k) (b : Fin n),G.Adj (v (r i).val) (v j.val)→G.Adj (v (r a).val) (v b.val)→
      label i j=label a b→i=a ∧ j=b)
    (outside : ∀ i j,i<j → ∀ x,Far n v x→G.Adj (v (r i).val) x→¬G.Adj (v (r j).val) x) : False := by
  classical
  let Z := {x : V // Far n v x}
  let D := Σ i : Fin k,{x : V // G.Adj (v (r i).val) x}
  have select (d : D) : ∃ z : Fin cap ⊕ Z,
      (∃ j : Fin n,∃ a : Fin cap,z=Sum.inl a ∧ v j.val=d.2.val ∧ a.val=label d.1 j) ∨
      (∃ x : Z,z=Sum.inr x ∧ x.val=d.2.val) := by
    by_cases far : Far n v d.2.val
    · exact ⟨Sum.inr ⟨d.2.val,far⟩,Or.inr ⟨_,rfl,rfl⟩⟩
    unfold Far at far
    push Not at far
    obtain ⟨j,eq⟩ := far
    have valid := d.2.property
    rw [←eq] at valid
    let a : Fin cap := ⟨label d.1 j,range _ _ valid⟩
    exact ⟨Sum.inl a,Or.inl ⟨j,a,rfl,eq,rfl⟩⟩
  choose send good using select
  have once : Function.Injective send := by
    rintro ⟨i,x,hx⟩ ⟨a,y,hy⟩ eq
    obtain (⟨j,t,e,h,lab⟩|⟨z,e,h⟩) := good ⟨i,x,hx⟩ <;>
      obtain (⟨b,u,f,l,val⟩|⟨w,f,l⟩) := good ⟨a,y,hy⟩ <;> rw [e,f] at eq
    · change v j.val=x at h
      change v b.val=y at l
      subst x y
      have same : t=u := Sum.inl.inj eq
      have labels : label i j=label a b := lab.symm.trans ((congrArg Fin.val same).trans val)
      obtain ⟨rfl,rfl⟩ := unique i j a b hx hy labels
      rfl
    · cases eq
    · cases eq
    have same : z=w := Sum.inr.inj eq
    subst w
    change z.val=x at h
    change z.val=y at l
    subst x y
    have ij : i=a := by
      rcases lt_trichotomy i a with lt|e|gt
      · exact (outside i a lt z.val z.property hx hy).elim
      · exact e
      exact (outside a i gt z.val z.property hy hx).elim
    subst a
    rfl
  have bound := Fintype.card_le_of_injective send once
  rw [Fintype.card_sigma,Fintype.card_sum,Fintype.card_fin] at bound
  change (∑ i : Fin k,degree G.Adj (v (r i).val))≤cap+Fintype.card Z at bound
  have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>minimum (v (r i).val))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at sum
  have order := count v inj
  change Fintype.card Z+n≤Fintype.card V at order
  omega

#print axioms total
end Erdos556External.C13ThetaCount

namespace Erdos556External.C13ThetaProof
open GraphBicycles ActualOddBase SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open C13ThetaTrace C13ThetaCount
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

abbrev Rows (p q k : Nat) := Fin k→Fin (p+q+3)

def put (m i j : Nat) : Nat := m ||| pair i j

def External {p q k : Nat} (m : Nat) (r : Rows p q k) (data : Fin k→Fin k→Nat) : Prop :=
  (∀ a : Fin (p+q+4),arc m a.val (p+q+3)=false ∧ arc m (p+q+3) a.val=false) ∧
  ∀ i j : Fin k,i<j→valid p q (put (put m (r i).val (p+q+3)) (r j).val (p+q+3)) (p+q+4) (data i j)=true

instance {p q k : Nat} (m : Nat) (r : Rows p q k) (data : Fin k→Fin k→Nat) :
    Decidable (External (p:=p) (q:=q) m r data) := by unfold External;infer_instance

def Internal {p q k : Nat} (m cap : Nat) (r : Rows p q k) (code : Fin k→Fin (p+q+3)→Nat)
    (block : Fin k→Fin (p+q+3)→Fin k→Fin (p+q+3)→Nat) : Prop :=
  ∀ i : Fin k,∀ j : Fin (p+q+3),
    let a := r i
    let M := put m a.val j.val
    let c := code i j
    if c<cap then
      ∀ h : Fin k,∀ l : Fin (p+q+3),code h l=c →
        (i=h ∧ j=l) ∨ valid p q (put M (r h).val l.val) (p+q+3) (block i j h l)=true
    else a=j ∨ valid p q M (p+q+3) (c-cap)=true

instance {p q k : Nat} (m cap : Nat) (r : Rows p q k) (code : Fin k→Fin (p+q+3)→Nat)
    (block : Fin k→Fin (p+q+3)→Fin k→Fin (p+q+3)→Nat) : Decidable (Internal (p:=p) (q:=q) m cap r code block) := by
  unfold Internal
  infer_instance

structure Board {V : Type} [Fintype V] (G : SimpleGraph V) (v : Nat→V) (p q δ : Nat) : Prop where
  roof : p+q≤21
  minimum : ∀ x,δ≤degree G.Adj x
  inj : ∀ i j,i<(p+q+3)→j<(p+q+3)→v i=v j→i=j
  impossible : ∀ {w : Nat→V} {cap m code : Nat},
    p+q+3≤cap → (∀ i,i<p+q+3 → w i=v i) →
    (∀ i j,i<cap→j<cap→w i=w j→i=j) → Sound G w cap m → valid p q m cap code=true → False
  margin : Fintype.card V+2≤4*δ

theorem score {V : Type} [Fintype V] {p q δ k m cap : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v p q δ)
    (cost : cap+Fintype.card V<k*δ+(p+q+3))
    (r : Rows p q k) (outer : Fin k→Fin k→Nat) (cert : External (p:=p) (q:=q) m r outer)
    (code : Fin k→Fin (p+q+3)→Nat) (block : Fin k→Fin (p+q+3)→Fin k→Fin (p+q+3)→Nat)
    (table : Internal (p:=p) (q:=q) m cap r code block) : Deny G v (p+q+3) m := by
  intro sound
  have roof := board.roof
  have hit (i : Fin k) (j : Fin (p+q+3)) (e : G.Adj (v (r i).val) (v j.val)) :
      Sound G v (p+q+3) (put m (r i).val j.val) :=
    add sound (by have:=j.isLt;omega) (by have:=(r i).isLt;omega) (by omega) e
  have range (i : Fin k) (j : Fin (p+q+3)) (e : G.Adj (v (r i).val) (v j.val)) : code i j < cap := by
    by_contra high
    have t := table i j
    dsimp only at t
    rw [ite_eq_right high] at t
    rcases t with same|kill
    · rw [same] at e
      exact G.irrefl e
    exact board.impossible (Nat.le_refl _) (fun _ _=>rfl) board.inj (hit _ _ e) kill
  apply total (n:=p+q+3) G board.minimum v board.inj r cost code range
  · intro i j a b x y eq
    have t := table i j
    dsimp only at t
    rw [ite_eq_left (range i j x)] at t
    rcases t a b eq.symm with same|kill
    · exact same
    exact (board.impossible (Nat.le_refl _) (fun _ _=>rfl) board.inj (add (hit _ _ x) (by have:=b.isLt;omega)
      (by have:=(r a).isLt;omega) (by omega) y) kill).elim
  intro i j lt x far left right
  let w (u : Nat) := if u<(p+q+3) then v u else x
  have inj : ∀ a b,a<(p+q+4)→b<(p+q+4)→w a=w b→a=b := by
    intro a b ha hb eq
    unfold w at eq
    split_ifs at eq with sa sb sb
    · exact board.inj _ _ sa sb eq
    · exact (far ⟨a,sa⟩ eq).elim
    · exact (far ⟨b,sb⟩ eq.symm).elim
    omega
  have lift : Sound G w (p+q+4) m := by
    intro a b ha hb edge
    have safe : a<(p+q+3) ∧ b<(p+q+3) := by
      constructor
      · by_contra no
        rw [show a=(p+q+3) by omega] at edge
        exact Bool.noConfusion ((cert.1 ⟨b,hb⟩).2.symm.trans edge)
      by_contra no
      rw [show b=(p+q+3) by omega] at edge
      exact Bool.noConfusion ((cert.1 ⟨a,ha⟩).1.symm.trans edge)
    unfold w
    rw [ite_eq_left safe.1,ite_eq_left safe.2]
    exact sound _ _ safe.1 safe.2 edge
  have known (a : Fin k) (e : G.Adj (v (r a).val) x) : G.Adj (w (r a).val) (w (p+q+3)) := by
    unfold w
    rw [ite_eq_left (r a).isLt,ite_eq_right (lt_irrefl _)]
    exact e
  exact board.impossible (w:=w) (by omega) (fun i h=>by unfold w;rw [ite_eq_left h]) inj
    (add (add lift (by omega) (by have:=(r i).isLt;omega) (by omega) (known i left))
      (by omega) (by have:=(r j).isLt;omega) (by omega) (known j right)) (cert.2 i j lt)

#print axioms score
end Erdos556External.C13ThetaProof



namespace Erdos556External.C13ThetaProof
open SimpleGraph C13ThetaCount C13ThetaTrace
set_option autoImplicit false
set_option maxHeartbeats 1300000

def Forward (p q i g a b : Nat) : Prop :=
  (a+1=b ∧ b<p+1) ∨ (a+1=b ∧ p+1≤a ∧ b≤p+q+1) ∨
  (a=i ∧ b=p+1) ∨ (a=i+g ∧ b=p+q+1) ∨ (a=0 ∧ b=p) ∨
  (a=0 ∧ b=p+q+2) ∨ (a=p ∧ b=p+q+2)
instance (p q i g a b : Nat) : Decidable (Forward p q i g a b) := by unfold Forward;infer_instance

def Cover (p q i g m : Nat) : Prop :=
  ∀ a b : Fin (p+q+3),arc m a.val b.val=true →
    Forward p q i g a.val b.val ∨ Forward p q i g b.val a.val
instance (p q i g m : Nat) : Decidable (Cover p q i g m) := by unfold Cover;infer_instance

def Paid (p q i g : Nat) : Prop :=
  ∀ {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V},
  Board G v p q δ → (∀ a b,a<p+q+3→b<p+q+3→Forward p q i g a b→G.Adj (v a) (v b)) → False

theorem paid {p q i g m : Nat} (cover : Cover p q i g m)
    (proof : ∀ {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V},
      Board G v p q δ → Deny G v (p+q+3) m) : Paid p q i g := by
  intro V _ δ G v board first
  apply proof board
  intro a b sa sb edge
  rcases cover ⟨a,sa⟩ ⟨b,sb⟩ edge with hit|hit
  · exact first _ _ sa sb hit
  exact (first _ _ sb sa hit).symm

theorem cycle {p q i g m code : Nat} (cover : Cover p q i g m)
    (witness : valid p q m (p+q+3) code=true) : Paid p q i g := by
  refine paid cover ?_
  intro V _ δ G v board sound
  exact board.impossible (Nat.le_refl _) (fun _ _=>rfl) board.inj sound witness

#print axioms paid
#print axioms cycle
end Erdos556External.C13ThetaProof
