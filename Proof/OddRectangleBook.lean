module
import all Erdos556External.BipartiteLayerTransport
import all Erdos556External.ActualFamilyEdgeCount
import all Erdos556External.JoinAtPathEndpoint

/-! Christian Hissibini, private. Avoiding extension by two forces pairwise
disjoint missing rectangles along any family of similarly oriented edges. -/
namespace Erdos556External.OddRectangle
open Erdos556 Erdos556.OddWindows RamseyC9 LayerRoutes BipartiteLayerTransport
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
universe u

variable {V : Type u} {R : V → V → Prop} {L : List V}
  {p : Nat} {x y : V}

def point (P : Route R L p x y) (t : Nat) := P.path.vertex ⟨min t p,by omega⟩

theorem node (P : Route R L p x y) (j : Fin (p+1)) : point P j.val=P.path.vertex j := by
  exact congrArg P.path.vertex (Fin.ext (show min j.val p=j.val by omega))

theorem in_nodes (P : Route R L p x y) (i : Nat) : point P i∈L := P.inside _

theorem same (P : Route R L p x y) {i j} (a : i≤p) (b : j≤p)
    (e : point P i=point P j) : i=j := by
  have index := congrArg Fin.val (P.path.injective e)
  change min i p=min j p at index
  omega

theorem link (P : Route R L p x y) {i j} (a : i+1=j) (b : j≤p) :
    R (point P i) (point P j) := by
  subst j
  simp only [point,min_eq_left b,min_eq_left (by omega : i≤p)]
  exact P.path.step ⟨i,by omega⟩

theorem splice (sym : ∀ a b,R a b→R b a) (P : Route R L p x y)
    (i j : Nat) (le : i≤j) (room : j<p)
    (u v : V) (uin : u∈L) (vin : v∈L) (diff : u≠v)
    (fresh : ∀ t,point P t≠u) (fresh' : ∀ t,point P t≠v)
    (start : R (point P i) u) (finish : R v (point P (j+1)))
    (join : (i=j ∧ R u v) ∨ (i<j ∧ R u (point P j) ∧ R (point P (i+1)) v)) :
    Nonempty (Route R L (p+2) x y) := by
  let f (t : Nat) := if t≤ i then point P t else if t=i+1 then u
    else if t≤j+1 then point P (i+j+2-t) else if t=j+2 then v else point P (t-2)
  have valid (t) : f t∈L := by
    unfold f;split_ifs <;> first|exact uin|exact vin|exact in_nodes _ _
  have inj (a b : Nat) (ab : a<b) (bound : b≤p+2) : f a≠f b := by
    intro e
    unfold f at e
    split_ifs at e <;> first
      | omega
      | exact diff e
      | exact diff e.symm
      | exact fresh _ e
      | exact fresh _ e.symm
      | exact fresh' _ e
      | exact fresh' _ e.symm
      | have := same P (by omega) (by omega) e; omega
  have step (t) (fits : t<p+2) : R (f t) (f (t+1)) := by
    by_cases atI : t=i
    · subst t
      rw [show f i=point P i by simp [f],show f (i+1)=u by simp [f]]
      exact start
    by_cases second : t=i+1
    · subst t
      rw [show f (i+1)=u by simp [f]]
      rcases join with ⟨eq,e⟩|⟨lt,e,_⟩
      · rw [show f (i+1+1)=v by unfold f;split_ifs<;>first|omega|rfl]
        exact e
      rw [show f (i+1+1)=point P j by
        unfold f;split_ifs<;>first|omega|exact congrArg (point P) (by omega)]
      exact e
    by_cases penult : t=j+1
    · subst t
      rw [show f (j+1)=point P (i+1) by
        unfold f;split_ifs<;>first|omega|exact congrArg (point P) (by omega),
        show f (j+1+1)=v by unfold f;split_ifs<;>first|omega|rfl]
      exact (join.resolve_left (fun e=>by omega)).2.2
    by_cases last : t=j+2
    · subst t
      rw [show f (j+2)=v by unfold f;split_ifs<;>first|omega|rfl,
        show f (j+2+1)=point P (j+1) by
          unfold f;split_ifs<;>first|omega|exact congrArg (point P) (by omega)]
      exact finish
    unfold f
    split_ifs <;> first|omega|exact link P (by omega) (by omega)|exact sym _ _ (link P (by omega) (by omega))
  let Q : Path R (p+2+1) := {
    vertex:=fun i=>f i.val
    injective:=by
      intro i j e
      rcases lt_trichotomy i.val j.val with h|h|h
      · exact False.elim (inj _ _ h (by omega) e)
      · exact Fin.ext h
      exact False.elim (inj _ _ h (by omega) e.symm)
    step:=fun j=>step _ j.isLt }
  refine ⟨⟨Q,?_,?_,fun i=>valid i.val⟩⟩
  · change f 0=x
    rw [show f 0=point P 0 by simp [f]]
    exact (node P 0).trans P.starts
  change f (p+2)=y
  rw [show f (p+2)=point P p by unfold f;split_ifs<;>first|omega|exact congrArg (point P) (by omega)]
  exact (node P (Fin.last p)).trans P.ends

theorem disjoint (sym : ∀ a b,R a b→R b a)
    (P : Route R L p x y) (stuck : ¬Nonempty (Route R L (p+2) x y))
    (i j : Nat) (lt : i<j) (room : j<p)
    (u v : V) (uin : u∈L) (vin : v∈L) (diff : u≠v)
    (fresh : ∀ t,point P t≠u) (fresh' : ∀ t,point P t≠v)
    (left : R (point P i) u ∧ R (point P (i+1)) v)
    (right : R (point P j) u ∧ R (point P (j+1)) v) : False :=
  stuck (splice sym P i j lt.le room u v uin vin diff fresh fresh' left.1
    (sym _ _ right.2) (Or.inr ⟨lt,sym _ _ right.1,left.2⟩))

#print axioms splice
#print axioms disjoint
end Erdos556External.OddRectangle

namespace Erdos556External.OddBipRectangles
open Erdos556 RamseyC9 LayerRoutes BipartiteLayerTransport OddRectangle
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {N d p : Nat} {R : Fin N → Fin N → Prop} {x y : Fin N}
    {sides : Bool → List (Fin N)}

noncomputable def neighbours (R : Fin N → Fin N → Prop) (z : Fin N) (L : List (Fin N)) :=
  L.toFinset.filter (fun u=>R z u)

noncomputable def missing (R : Fin N → Fin N → Prop) (sides : Bool → List (Fin N)) (i : Bool) :=
  ((sides (!i)).toFinset ×ˢ (sides i).toFinset).filter (fun e=>¬R e.1 e.2)

structure System (R : Fin N → Fin N → Prop) (sides : Bool → List (Fin N)) (d : Nat) : Prop where
  sym : ∀ x y,R x y→R y x
  apart : ∀ i,∀ a∈sides i,∀ b∈sides (!i),a≠b
  stable : ∀ i,∀ a∈sides i,∀ b∈sides i,a≠b → ¬R a b
  degree : ∀ i,∀ a∈sides i,d≤(neighbours R a (sides (!i))).card

theorem mem {x : Fin N} {i} (hx : x∈sides i) : x∈pool sides := by
  cases i
  · exact List.mem_append_left _ hx
  exact List.mem_append_right _ hx

theorem next (H : System R sides d) {i} (hx : x∈sides i) (hy : y∈pool sides)
    (diff : x≠y) (adj : R x y) : y∈sides (!i) := by
  have not : y∉sides i := fun h=>H.stable _ _ hx _ h diff adj
  cases i
  · exact (List.mem_append.mp hy).resolve_left not
  exact (List.mem_append.mp hy).resolve_right not

theorem trace (H : System R sides d) (P : Route R (pool sides) p x y)
    {i} (hx : x∈sides i) (t : Nat) (fits : t≤p) :
    point P t∈sides (if t%2=0 then i else !i) := by
  induction t with
  | zero =>
    have e : point P 0=x := (node P 0).trans P.starts
    simp [e,hx]
  | succ t ih =>
    have prior := ih (by omega)
    have neq : point P t≠point P (t+1) := fun e=>by
      have := same P (by omega) fits e
      omega
    have hit := next H prior (in_nodes P (t+1)) neq (link P rfl fits)
    rw [show (if (t+1)%2=0 then i else !i) = !(if t%2=0 then i else !i) by
      split_ifs <;> first | omega | rfl | simp]
    exact hit

noncomputable def inside (P : Route R (pool sides) p x y) (j : Bool) :=
  ((sides j).toFinset).filter (fun u=>∃ t,point P t=u)

private theorem positions (H : System R sides d) (P : Route R (pool sides) p x y)
    {i} (hx : x∈sides i) (j : Bool) :
    (inside P j).card≤(p+2)/2 := by
  classical
  let C := (Finset.range (p+1)).filter fun t=>(if t%2=0 then i else !i)=j
  have includes : inside P j⊆C.image (point P) := by
    intro u hu
    obtain ⟨old,t,rfl⟩ := Finset.mem_filter.mp hu
    have eq : point P (min t p)=point P t := by simp [point]
    refine Finset.mem_image.mpr ⟨min t p,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),?_⟩,eq⟩
    have atJ := List.mem_toFinset.mp old
    have atC := trace H P hx (min t p) (by omega)
    rw [eq] at atC
    generalize (if (min t p)%2=0 then i else !i)=b at *
    by_contra ne
    have flip : b= !j := by cases b<;>cases j<;>simp_all
    rw [flip] at atC
    exact H.apart _ _ atJ _ atC rfl
  refine (Finset.card_le_card includes).trans (Finset.card_image_le.trans ?_)
  have cap : C.card≤(Finset.range ((p+2)/2)).card := by
    apply Finset.card_le_card_of_injOn (fun t : Nat=> t/2)
    · intro a ha
      have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      exact Finset.mem_range.mpr (show a/2<(p+2)/2 by omega)
    intro a ha b hb same
    have left := (Finset.mem_filter.mp ha).2
    have right := (Finset.mem_filter.mp hb).2
    change a/2=b/2 at same
    split_ifs at left right <;> first|omega|cases i<;>simp_all
  simpa using cap

noncomputable def lane (P : Route R (pool sides) p x y) (j : Bool) (t : Nat) :=
  neighbours R (point P t) (sides j) \ inside P j

theorem lane_count (H : System R sides d) (P : Route R (pool sides) p x y)
    {i} (hx : x∈sides i) {j t} (ht : point P t∈sides j) :
    d-(p+2)/2≤(lane P (!j) t).card := by
  have deg := H.degree _ _ ht
  have count := positions H P hx (!j)
  have union := Finset.card_sdiff_add_card_inter (neighbours R (point P t) (sides (!j))) (inside P (!j))
  have le := Finset.card_le_card (Finset.inter_subset_right (s₁:=neighbours R (point P t) (sides (!j)))
    (s₂:=inside P (!j)))
  unfold lane
  omega

theorem lane_info {P : Route R (pool sides) p x y} {j t u}
    (hu : u∈lane P j t) : u∈sides j ∧ R (point P t) u ∧ ∀ z,point P z≠u := by
  obtain ⟨inside',off⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨here,hit⟩ := Finset.mem_filter.mp inside'
  exact ⟨List.mem_toFinset.mp here,hit,fun z e=>off (Finset.mem_filter.mpr ⟨here,z,e⟩)⟩

theorem area (H : System R sides d) (P : Route R (pool sides) p x y)
    {i} (hx : x∈sides i) (stuck : ¬Nonempty (Route R (pool sides) (p+2) x y)) :
    (p+1)/2*((d-(p+2)/2)*(d-(p+2)/2))≤(missing R sides i).card := by
  classical
  let J := Finset.range ((p+1)/2)
  let box (a : Nat) := lane P (!i) (2*a) ×ˢ lane P i (2*a+1)
  have footprint (a) (ha : a∈J) : 2*a<p := by have := Finset.mem_range.mp ha;omega
  have cap (a) (ha : a∈J) : (d-(p+2)/2)*(d-(p+2)/2) ≤ (box a).card := by
    have fits := footprint a ha
    have A : point P (2*a)∈sides i := by
      simpa only [show 2*a%2=0 by omega,ite_true] using trace H P hx (2*a) (by omega)
    have B : point P (2*a+1)∈sides (!i) := by
      simpa only [show ¬ (2*a+1)%2=0 by omega,ite_false] using trace H P hx (2*a+1) (by omega)
    have h := lane_count H P hx B
    rw [Bool.not_not] at h
    exact (Nat.mul_le_mul (lane_count H P hx A) h).trans_eq (Finset.card_product _ _).symm
  have occupy : J.biUnion box⊆missing R sides i := by
    rintro ⟨u,v⟩ h
    obtain ⟨a,ha,e⟩ := Finset.mem_biUnion.mp h
    obtain ⟨eu,ev⟩ := Finset.mem_product.mp e
    obtain ⟨uIn,au,freeU⟩ := lane_info eu
    obtain ⟨vIn,av,freeV⟩ := lane_info ev
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨List.mem_toFinset.mpr uIn,
      List.mem_toFinset.mpr vIn⟩,?_⟩
    exact fun uv=>stuck (splice H.sym P _ _ le_rfl (footprint a ha) _ _ (mem uIn) (mem vIn)
      (H.apart i v vIn u uIn).symm freeU freeV au (H.sym _ _ av) (Or.inl ⟨rfl,uv⟩))
  have apart : (↑J : Set Nat).PairwiseDisjoint box := by
    intro a ha b hb diff
    apply Finset.disjoint_left.mpr
    rintro ⟨u,v⟩ atA atB
    obtain ⟨eu,ev⟩ := Finset.mem_product.mp atA
    obtain ⟨fu,fv⟩ := Finset.mem_product.mp atB
    obtain ⟨uIn,au,freeU⟩ := lane_info eu
    obtain ⟨vIn,av,freeV⟩ := lane_info ev
    have bu := (lane_info fu).2.1
    have bv := (lane_info fv).2.1
    have neq := (H.apart i v vIn u uIn).symm
    rcases lt_or_gt_of_ne diff with lt|gt
    · exact OddRectangle.disjoint H.sym P stuck _ _ (by omega : 2*a<2*b) (footprint b hb)
        u v (mem uIn) (mem vIn) neq freeU freeV ⟨au,av⟩ ⟨bu,bv⟩
    exact OddRectangle.disjoint H.sym P stuck _ _ (by omega : 2*b<2*a) (footprint a ha)
      u v (mem uIn) (mem vIn) neq freeU freeV ⟨bu,bv⟩ ⟨au,av⟩
  have total := Finset.card_le_card occupy
  rw [Finset.card_biUnion apart] at total
  have counted := (Finset.sum_le_sum (s:=J) cap).trans total
  simpa only [Finset.sum_const,J,Finset.card_range,Nat.nsmul_eq_mul] using counted

#print axioms area
end Erdos556External.OddBipRectangles

namespace Erdos556External.OddBipSeeds
open Erdos556 LayerRoutes BipartiteLayerTransport OddBipRectangles
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {N d p : Nat} {R : Fin N → Fin N → Prop} {x y : Fin N}
    {sides : Bool → List (Fin N)}

theorem reverse (H : System R sides d) (P : Route R (pool sides) p x y) :
    Nonempty (Route R (pool sides) p y x) := by
  obtain ⟨Q,a,b,all⟩ := JoinAtPathEndpoint.reverse H.sym P.path
  refine ⟨⟨Q,a.trans P.ends,b.trans P.starts,?_⟩⟩
  intro i
  obtain ⟨j,e⟩:=all i
  rw [e]
  exact P.inside j

private theorem pick (H : System R sides d) (stock : 10≤d) {i}
    (hx : x∈sides i) (y : Fin N) : ∃ v∈sides (!i),R x v ∧ v≠y := by
  have large := H.degree _ _ hx
  obtain ⟨a,ha,b,hb,diff⟩ := Finset.one_lt_card.mp (by omega : 1<(neighbours R x (sides (!i))).card)
  obtain ⟨v,hv,vy⟩ : ∃ v∈neighbours R x (sides (!i)),v≠y := by
    by_cases e : a=y
    · exact ⟨b,hb,e ▸ diff.symm⟩
    exact ⟨a,ha,e⟩
  exact ⟨v,List.mem_toFinset.mp (Finset.mem_filter.mp hv).1,(Finset.mem_filter.mp hv).2,vy⟩

theorem common (H : System R sides d) {i} (hx : x∈sides i) (hy : y∈sides i)
    (avoid : Finset (Fin N)) (small : (sides (!i)).length+avoid.card<2*d) :
    ∃ z∈sides (!i), R x z ∧ R y z ∧ z∉avoid := by
  let A:=neighbours R x (sides (!i))
  let B:=neighbours R y (sides (!i))
  have cap : (A∪B).card≤(sides (!i)).length :=
    (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))).trans (List.toFinset_card_le _)
  have many : d≤A.card := H.degree _ _ hx
  have more : d≤B.card := H.degree _ _ hy
  have bound := Finset.card_union_add_card_inter A B
  by_contra! no
  have bad : A∩B⊆avoid := by
    intro z hz
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hz
    exact no z (List.mem_toFinset.mp (Finset.mem_filter.mp a).1) (Finset.mem_filter.mp a).2
      (Finset.mem_filter.mp b).2
  have := Finset.card_le_card bad
  omega

private theorem route3 {a b : Fin N} (distinct : [x,a,b,y].Nodup)
    (xa : R x a) (ab : R a b) (by' : R b y)
    (inside : [x,a,b,y]⊆pool sides) : Nonempty (Route R (pool sides) 3 x y) := by
  let tail : Route R [y] 0 y y := {
    path:={ vertex:=fun _=>y,injective:=fun i j _=>Fin.ext (by have := i.isLt;have := j.isLt;omega)
            step:=by intro i;have := i.isLt;omega }
    starts:=rfl,ends:=rfl,inside:=fun _=>List.mem_singleton_self _ }
  simp only [List.nodup_cons] at distinct
  exact ⟨(((tail.prepend b distinct.2.2.1 by').prepend a distinct.2.1 ab).prepend x
    distinct.1 xa).widen inside⟩

theorem three (H : System R sides d) (stock : 10≤d) {i}
    (hx : x∈sides i) (hy : y∈sides (!i)) (small : (sides i).length+1<2*d) :
    Nonempty (Route R (pool sides) 3 x y) := by
  obtain ⟨v,hv,xv,vy⟩ := pick H stock hx y
  obtain ⟨z,hz,vz,yz,zx⟩ := common H hv hy {x} (by simpa)
  rw [Bool.not_not] at hz
  have ne : x≠z := fun e=>zx (Finset.mem_singleton.mpr e.symm)
  refine route3 ?_ xv vz (H.sym _ _ yz) ?_
  · simp [List.nodup_cons,List.not_mem_nil,H.apart _ _ hx _ hv,ne,H.apart _ _ hx _ hy,
      (H.apart _ _ hz _ hv).symm,vy,H.apart _ _ hz _ hy]
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact mem hx
  · exact mem hv
  · exact mem hz
  exact mem hy

private theorem connect {i} (H : System R sides d) {z u v}
    (hx : x∈sides i) (hy : y∈sides i) (hz : z∈sides i)
    (hu : u∈sides (!i)) (hv : v∈sides (!i)) (xy : x≠y) (zx : z≠x) (zy : z≠y)
    (uv : u≠v) (xu : R x u) (zu : R z u) (zv : R z v) (yv : R y v) :
    Nonempty (Route R (pool sides) 4 x y) := by
  let tail : Route R [y] 0 y y := {
    path:={ vertex:=fun _=>y,injective:=fun i j _=>Fin.ext (by have := i.isLt;have := j.isLt;omega)
            step:=by intro i;have := i.isLt;omega }
    starts:=rfl,ends:=rfl,inside:=fun _=>List.mem_singleton_self _ }
  have nd : [x,u,z,v,y].Nodup := by
    simp [List.nodup_cons,H.apart _ _ hx _ hu,zx.symm,H.apart _ _ hx _ hv,xy,
      (H.apart _ _ hz _ hu).symm,uv,(H.apart _ _ hy _ hu).symm,H.apart _ _ hz _ hv,
      zy,(H.apart _ _ hy _ hv).symm]
  simp only [List.nodup_cons] at nd
  let P:=(((tail.prepend v nd.2.2.2.1 (H.sym _ _ yv)).prepend z nd.2.2.1 zv).prepend u
    nd.2.1 (H.sym _ _ zu)).prepend x nd.1 xu
  refine ⟨P.widen ?_⟩
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl
  · exact mem hx
  · exact mem hu
  · exact mem hz
  · exact mem hv
  exact mem hy

theorem four (H : System R sides d) (stock : 10≤d) {i}
    (hx : x∈sides i) (hy : y∈sides i) (xy : x≠y)
    (total : (pool sides).length+3≤4*d) (cap : (sides i).length≤20) :
    Nonempty (Route R (pool sides) 4 x y) := by
  by_cases small : (sides i).length+2<2*d
  · obtain ⟨u,hu,xu,_⟩ := pick H stock hx y
    obtain ⟨v,hv,yv,vu⟩ := pick H stock hy u
    obtain ⟨z,hz,uz,vz,off⟩ := common H hu hv {x,y} (by simpa [xy])
    rw [Bool.not_not] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at off
    exact connect H hx hy hz hu hv xy off.1 off.2 vu.symm xu (H.sym _ _ uz) (H.sym _ _ vz) yv
  have other : (sides (!i)).length<2*d := by
    have eq : (sides i).length+(sides (!i)).length=(pool sides).length := by
      cases i<;>simp [pool,Nat.add_comm]
    omega
  let T := neighbours R x (sides (!i))
  have big : 10≤T.card := stock.trans (H.degree _ _ hx)
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by omega : 1<T.card)
  obtain ⟨c,hc0⟩ := Finset.card_pos.mp (show 0<((T.erase a).erase b).card by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ab.symm,hb⟩),Finset.card_erase_of_mem ha]
    omega)
  obtain ⟨cb,hc1⟩:=Finset.mem_erase.mp hc0
  obtain ⟨ca,hc⟩:=Finset.mem_erase.mp hc1
  have old (a) (ha : a∈T) : a∈sides (!i) := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
  let row := fun a=>neighbours R a (sides i) \ {x,y}
  have large (a) (ha : a∈T) : 8≤(row a).card := by
    have many := H.degree _ _ (old a ha)
    rw [Bool.not_not] at many
    have sub := Finset.card_sdiff_add_card_inter (neighbours R a (sides i)) {x,y}
    have bound : ((neighbours R a (sides i))∩{x,y}).card≤2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp [xy])
    unfold row
    omega
  by_contra stuck
  have sep (a b) (ha : a∈T) (hb : b∈T) (diff : a≠b) : Disjoint (row a) (row b) := by
    apply Finset.disjoint_left.mpr
    intro z first second
    obtain ⟨z1,off⟩:=Finset.mem_sdiff.mp first
    obtain ⟨z2,_⟩:=Finset.mem_sdiff.mp second
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at off
    have hz := List.mem_toFinset.mp (Finset.mem_filter.mp z1).1
    obtain ⟨v,hv,zv,yv,_⟩:=common H hz hy ∅ (by simpa)
    refine stuck ?_
    by_cases d : a=v
    · exact connect H hx hy hz (old _ hb) hv xy off.1 off.2 (d ▸ diff.symm)
        (Finset.mem_filter.mp hb).2 (H.sym _ _ (Finset.mem_filter.mp z2).2) zv yv
    exact connect H hx hy hz (old _ ha) hv xy off.1 off.2 d (Finset.mem_filter.mp ha).2
      (H.sym _ _ (Finset.mem_filter.mp z1).2) zv yv
  have sub (a) : row a⊆(sides i).toFinset :=
    fun z hz=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).1
  have bound := (Finset.card_le_card (Finset.union_subset (Finset.union_subset (sub a) (sub b)) (sub c))).trans
    ((List.toFinset_card_le _).trans cap)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨sep a c ha hc ca.symm,sep b c hb hc cb.symm⟩),
    Finset.card_union_of_disjoint (sep a b ha hb ab)] at bound
  have l:=large a ha
  have m:=large b hb
  have n:=large c hc
  omega

theorem numerical : ∀ d : Fin 12,∀ p : Fin 10,10≤d.val → 3≤p.val →
    (if d.val=10 then 98 else 128) ≤
      (p.val+1)/2*((d.val-(p.val+2)/2)*(d.val-(p.val+2)/2)) := by decide +kernel

theorem exact_paths (H : System R sides d) (stock : 10≤d) (upper : d≤11)
    (total : (pool sides).length+3≤4*d)
    (cap : ∀ i,(sides i).length≤20)
    (budget : ∀ i,(missing R sides i).card < (if d=10 then 98 else 128)) :
    ExactPaths R sides 4 11 := by
  intro i j x hx y hy neq k low high par
  have base : ∀ k,3≤k → k≤11 → parity i j k → Nonempty (Route R (pool sides) k x y) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro lo hi demand
      by_cases early : t≤4
      · by_cases e : i=j
        · subst j
          have eq : t=4 := by rw [parity,ite_eq_left rfl] at demand;omega
          subst t
          exact four H stock hx hy neq total (cap i)
        have eq : t=3 := by rw [parity,ite_eq_right e] at demand;omega
        subst t
        have flip : j= !i := by cases i <;> cases j <;> simp_all
        subst j
        by_cases small : (sides i).length+1<2*d
        · exact three H stock hx hy small
        have sum : (sides i).length+(sides (!i)).length=(pool sides).length := by
          cases i <;>simp [pool,Nat.add_comm]
        obtain ⟨P⟩ := three H stock hy (show x∈sides (!(!i)) by simpa) (by omega)
        exact reverse H P
      have prev : parity i j (t-2) := by
        unfold parity at *
        omega
      obtain ⟨P⟩ := ih (t-2) (by omega) (by omega) (by omega) prev
      by_contra none
      have blocked : ¬Nonempty (Route R (pool sides) (t-2+2) x y) := by
        rwa [show t-2+2=t by omega]
      have areaBound := area H P hx blocked
      have numbers : (if d=10 then 98 else 128) ≤
          (t-2+1)/2*((d-(t-2+2)/2)*(d-(t-2+2)/2)) :=
        numerical ⟨d,by omega⟩ ⟨t-2,by omega⟩ stock (show 3≤t-2 by omega)
      exact Nat.not_lt_of_ge (numbers.trans areaBound) (budget i)
  exact base k (by omega) high par

#print axioms exact_paths
end Erdos556External.OddBipSeeds
