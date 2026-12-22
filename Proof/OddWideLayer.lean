module
import all OddEarClosure
import all OddWideThin
import all Erdos556External.AnchorRepresentativeIndependence
namespace Erdos556External.OddWideLayer
open Erdos556 RamseyC9 BipartiteLayerTransport ActualBipartiteLayers
open SaturatedExterior ExteriorPartitionBudget MultipleLayerBudget
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {m : Nat}
variable {colour : Erdos556.EdgeColouring (8*m+1)} {blue : Fin 3} {k : Nat}

structure Seed (colour : Erdos556.EdgeColouring (8*m+1)) (blue : Fin 3) (k : Nat) where
  sides : Bool → List (Fin (8*m+1))
  once : (pool sides).Nodup
  independent : ∀ i,∀ x∈sides i,∀ y∈sides i,x≠y→colour x y≠blue
  paths : ExactPaths (fun x y=>colour x y=blue) sides k (2*m-1)

def useful (m : Nat) :=
  if m=10 then 1074 else if m=11 then 1297 else if m=12 then 1541 else if m=13 then 1806
  else if m=14 then 2092 else 2399

def price (m s : Nat) := max (m+4) (min (4*m-4) (s-(m+5))-(m+5))

structure Data (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x) (blue : Fin 3) where
  absent : ¬MonochromaticCycle (2*m+1) colour
  stable : ∀ xs : List (Fin (8*m+1)),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠blue) → xs.length≤4*m-4
  lo : 10≤m
  hi : m≤15
  dense : useful m≤(colourGraph colour sym blue).edgeCount
  n : Nat
  large : 6*m-1≤n
  B : Graph n
  two : B.IsTwoConnected
  nonbip : ¬B.Bipartite
  embed : Fin n ↪ Fin (8*m+1)
  subgraph : ∀ x y,B.Adj x y→colour (embed x) (embed y)=blue

variable {sym : ∀ x y,colour x y=colour y x}

noncomputable def Seed.order (A : Seed colour blue k) := (pool A.sides).length
noncomputable def Seed.rest (A : Seed colour blue k) := exterior A.sides
noncomputable def Seed.more (A : Seed colour blue k) := additions A.sides colour blue

theorem Seed.broad (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤2*m-2) :
    A.order≤7*m-5 := by
  have lo:=D.lo
  have less:=ActualLargeCutExclusion.order_bound (m:=m) (by omega)
    A.sides A.once colour sym blue A.independent A.paths small (by omega) D.absent D.stable
  unfold Seed.order;omega

theorem Seed.apart (A : Seed colour blue k) : ∀ i,∀ x∈A.sides i,∀ y∈A.sides (!i),x≠y := by
  intro i x hx y hy
  cases i
  · exact (List.nodup_append.mp A.once).2.2 x hx y hy
  exact ((List.nodup_append.mp A.once).2.2 y hy x hx).symm

noncomputable def Seed.next (A : Seed colour blue k) (D : Data colour sym blue)
    (small : k≤2*m-4) : Seed colour blue (k+2) := by
  have distinct (i : Bool) : (A.sides i).Nodup := by
    cases i
    · exact (List.nodup_append.mp A.once).1
    exact (List.nodup_append.mp A.once).2.1
  have lo:=D.lo
  have C := clean_actual_layers (m:=m) (by omega) A.sides colour sym blue A.paths
    distinct A.apart A.independent (by omega) D.absent 1 (by omega)
  exact ⟨grown A.sides A.more,List.nodup_append.mpr ⟨C.1 false,C.1 true,C.2.1 false⟩,
    C.2.2.1,C.2.2.2⟩

theorem Seed.size (A : Seed colour blue k) : A.order+A.rest.length=8*m+1 := by
  have eq := (exterior_partition A.sides A.once).length_eq
  simpa only [Seed.order,Seed.rest,List.length_append,List.length_finRange] using eq

theorem Seed.step (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤2*m-4) :
    (A.next D small).order=A.order+(pool A.more).length := by
  change (pool (grown A.sides A.more)).length=(pool A.sides).length+(pool A.more).length
  simp only [pool,grown,List.length_append]
  omega

theorem Seed.at_least_two (A : Seed colour blue k) (D : Data colour sym blue)
    (enough : 2*m+4≤A.order) :
    ∃ a b,D.embed a∈pool A.sides ∧ D.embed b∈pool A.sides ∧ a≠b := by
  classical
  let I := Finset.univ.map D.embed
  let Z := (pool A.sides).toFinset
  have size : Z.card=A.order := List.toFinset_card_of_nodup A.once
  have sz : I.card=D.n := by simp [I]
  have add := Finset.card_union_add_card_inter I Z
  have upper : (I∪Z).card≤8*m+1 := by simpa using Finset.card_le_univ (I∪Z)
  have large := D.large
  obtain ⟨x,hx,y,hy,diff⟩ := Finset.one_lt_card.mp (by omega : 1<(I∩Z).card)
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hx).1
  obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hy).1
  exact ⟨a,b,List.mem_toFinset.mp (Finset.mem_inter.mp hx).2,
    List.mem_toFinset.mp (Finset.mem_inter.mp hy).2,fun e=>diff (congrArg D.embed e)⟩

theorem Seed.deficit (A : Seed colour blue k) (D : Data colour sym blue)
    (enough : 2*m+4≤A.order) :
    ∃ p,p<A.rest.length ∧ 2*m+1<k+(p+2) ∧
      (colourGraph colour sym blue).edgeCountIn A.rest≤OddEarBudget.loss A.rest.length p := by
  obtain ⟨a,b,ha,hb,ab⟩ := A.at_least_two D enough
  have routes : ExactPaths (fun x y=>colour x y=blue) A.sides k (2*m+1-2) := by
    rw [show 2*m+1-2=2*m-1 by omega]
    exact A.paths
  exact OddEarSaturation.deficit sym D.absent (by omega) routes A.independent D.two D.nonbip
    D.embed D.subgraph a b ha hb ab

theorem cut_bound (A : Bool → List (Fin (8*m+1)))
    (free : ∀ i,∀ x∈A i,∀ y∈A i,x≠y→colour x y≠blue)
    (sym : ∀ x y,colour x y=colour y x) :
    (colourGraph colour sym blue).edgeCountIn (pool A)≤(pool A).length*(pool A).length/4 := by
  have cap := CutEdgeBudget.cut_edges_le (colourGraph colour sym blue) (A false) (A true)
    (fun x hx y hy e=>free false x hx y hy e.1 e.2)
    (fun x hx y hy e=>free true x hx y hy e.1 e.2)
  unfold pool
  rw [List.length_append]
  exact cap.trans (BalancedCutProduct.product_cap _ _)

theorem Seed.permute (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤2*m-4) :
    (pool (A.next D small).sides).Perm (pool A.more++pool A.sides) := by
  change ((A.sides false++A.more false)++(A.sides true++A.more true)).Perm
    ((A.more false++A.more true)++(A.sides false++A.sides true))
  have switch (x y z : List (Fin (8*m+1))) : (x++(y++z)).Perm (y++(x++z)) :=
    by simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=x) (l₂:=y)).append_right z
  simp only [List.append_assoc]
  refine (switch _ _ _).trans (List.Perm.append_left _ ?_)
  exact ((List.perm_append_comm (l₁:=A.sides false) (l₂:=A.sides true++A.more true))).trans
    (by rw [List.append_assoc]; exact (switch _ _ _).trans (List.Perm.append_left _ List.perm_append_comm))

theorem Seed.off (A : Seed colour blue k) (x) (hx : x∈A.rest) : x∉pool A.sides :=
  ((DistinctRepresentatives.mem_available x (List.finRange (8*m+1)) _).mp hx).2

theorem Seed.simple (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤2*m-4)
    (x) (hx : x∈(A.next D small).rest) :
    (colourGraph colour sym blue).degreeIn (pool A.sides) x≤1 := by
  have absent := (A.next D small).off x hx
  have outside : x∉pool A.sides := fun mem=>absent
    ((A.permute D small).mem_iff.mpr (List.mem_append_right _ mem))
  apply CutEdgeBudget.simple_degree_le_one _ _ A.once
  intro a ha b hb e1 e2
  by_contra diff
  have no (i) (a1 : a∈A.sides i) (b1 : b∈A.sides i) : False := by
    have member : x∈A.more (!i) := (additions_exhaustive _ _ _ _ _).mpr
      ⟨outside,by rw [Bool.not_not];exact ⟨a,a1,b,b1,diff,e1.2,e2.2⟩⟩
    have found : x∈pool A.more := by
      cases i
      · exact List.mem_append_right _ member
      exact List.mem_append_left _ member
    exact absent ((A.permute D small).mem_iff.mpr (List.mem_append_left _ found))
  have lo:=D.lo
  have cross := BipartiteLayerCleaning.no_opposite_touches (m:=m) (by omega) A.sides A.apart
    colour sym blue A.paths (by omega) (by omega) D.absent x outside
  rcases List.mem_append.mp ha with ha|ha <;> rcases List.mem_append.mp hb with hb|hb
  · exact no false ha hb
  · exact cross false a ha b hb e1.2 e2.2
  · exact cross true a ha b hb e1.2 e2.2
  exact no true ha hb

theorem Seed.more_part (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤2*m-4) :
    ((pool A.more)++(A.next D small).rest).Perm A.rest := by
  let B := A.next D small
  have split := exterior_partition B.sides B.once
  have swapped : (pool B.sides).Perm (pool A.sides++pool A.more) :=
    (A.permute D small).trans List.perm_append_comm
  have same := ((swapped.symm.append_right B.rest).trans split).trans
    (exterior_partition A.sides A.once).symm
  rw [List.append_assoc] at same
  exact (List.perm_append_left_iff _).mp same

theorem Seed.stopped (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤2*m-4) :
    pool A.more=[] → A.order≤OddWideShore.Weak.ceiling m := by
  intro empty
  classical
  have lo:=D.lo
  let X:=(A.sides false).toFinset
  let Y:=(A.sides true).toFinset
  let E:=A.rest.toFinset
  let H:=colourGraph colour sym blue
  have xnd : (A.sides false).Nodup:=(List.nodup_append.mp A.once).1
  have ynd : (A.sides true).Nodup:=(List.nodup_append.mp A.once).2.1
  have endp:A.rest.Nodup:=(List.nodup_append.mp
    ((exterior_partition A.sides A.once).nodup_iff.mpr (List.nodup_finRange _))).2.1
  have size : X.card+Y.card=A.order := by
    rw [show X.card=(A.sides false).length from List.toFinset_card_of_nodup xnd,
      show Y.card=(A.sides true).length from List.toFinset_card_of_nodup ynd]
    exact List.length_append.symm
  by_contra! large
  have rest:=A.more_part D small
  rw [empty,List.nil_append] at rest
  have unique (x) (hx:x∈A.rest) (u v) (hu:u∈pool A.sides) (hv:v∈pool A.sides)
      (a:H.Adj x u) (b:H.Adj x v) : u=v := by
    let F:=(pool A.sides).toFinset.filter (H.Adj x)
    have count : F.card=H.degreeIn (pool A.sides) x:=A.once.card_eq_countP
    exact Finset.card_le_one.mp (count.trans_le (A.simple D small x (rest.mem_iff.mpr hx)))
      u (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu,a⟩)
      v (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv,b⟩)
  have assignment (x) : ∃ v, (x∈A.rest →
      ((v∈pool A.sides → H.Adj x v) ∧ ∀ y∈pool A.sides,H.Adj x y→y=v)) := by
    by_cases h : ∃ v∈pool A.sides,H.Adj x v
    · obtain ⟨v,hv,e⟩:=h
      exact ⟨v,fun hx=>⟨fun _=>e,fun y hy d=>unique x hx y v hy hv d e⟩⟩
    exact ⟨x,fun hx=>⟨fun hit=>False.elim (A.off _ hx hit),fun y hy d=>False.elim (h ⟨y,hy,d⟩)⟩⟩
  choose f how using assignment
  have mem {x} (h:x∈X∪Y) : x∈pool A.sides := by
    rcases Finset.mem_union.mp h with l|r
    · exact List.mem_append_left _ (List.mem_toFinset.mp l)
    exact List.mem_append_right _ (List.mem_toFinset.mp r)
  have valid (i) : OddWideShore.Free H (A.sides i).toFinset := by
    intro x hx y hy edge
    exact A.independent i x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) edge.1 edge.2
  have thin : OddWideShore.Weak.Thin H X Y E f := {
    left:=valid false
    right:=valid true
    sep:=Finset.disjoint_left.mpr (fun _ hx hy=>A.apart false _ (List.mem_toFinset.mp hx)
      _ (List.mem_toFinset.mp hy) rfl)
    off:=Finset.disjoint_left.mpr (fun _ h k=>A.off _ (List.mem_toFinset.mp k) (mem h))
    total:=by rw [size,show E.card=A.rest.length from List.toFinset_card_of_nodup endp];exact A.size
    touch:=fun _ hx _ h e=>(how _ (List.mem_toFinset.mp hx)).2 _ (mem h) e
    anchored:=by
      intro x hx y hy xy same
      have ex:=List.mem_toFinset.mp hx
      have ey:=List.mem_toFinset.mp hy
      have active : f x∈X∪Y ∧ f y∈X∪Y:=same.elim
        (fun h=>⟨Finset.mem_union_left _ h.1,Finset.mem_union_left _ h.2⟩)
        (fun h=>⟨Finset.mem_union_right _ h.1,Finset.mem_union_right _ h.2⟩)
      have ax:=(how _ ex).1 (mem active.1)
      have ay:=(how _ ey).1 (mem active.2)
      by_contra ne
      have impossible (i) (a:f x∈A.sides i) (b:f y∈A.sides i) : False :=
        AnchorRepresentativeIndependence.distinct_anchors_forbid_exterior_blue_edge
          (m:=m) (by omega) A.sides colour sym blue A.paths (by omega) (by omega) D.absent
          i _ _ a b ne x y (A.off _ ex) (A.off _ ey) xy.1 ax.2 ay.2 xy.2
      exact same.elim (fun h=>impossible false (List.mem_toFinset.mp h.1) (List.mem_toFinset.mp h.2))
        (fun h=>impossible true (List.mem_toFinset.mp h.1) (List.mem_toFinset.mp h.2))
    stable:=by
      intro T clear
      have cap:=D.stable T.toList T.nodup_toList (by
        intro a ha b hb ne e
        exact clear _ (Finset.mem_toList.mp ha) _ (Finset.mem_toList.mp hb) ⟨ne,e⟩)
      rwa [Finset.length_toList] at cap
    clear:=OddWideShore.clear (by omega) D.absent }
  have bound:=OddWideShore.Weak.order thin D.lo D.hi
  omega

private theorem stepBound {k : Nat} (D : Data colour sym blue) (A : Seed colour blue k)
    (small : k≤2*m-2) (margin : k+2*(7*m-5-A.order)≤2*m-4) :
    A.order≤OddWideShore.Weak.ceiling m := by
  have hi:=D.hi
  have lo:=D.lo
  have top:=A.broad D small
  have short : k≤2*m-4 := by omega
  by_cases done : pool A.more=[]
  · exact A.stopped D short done
  have fresh:=List.length_pos_of_ne_nil done
  have size:=A.step D short
  have next:=(A.next D short).broad D (by omega)
  have limit:=stepBound D (A.next D short) (by omega) (by omega)
  omega
termination_by 7*m-5-A.order
decreasing_by omega

theorem Seed.upper (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤8) :
    A.order≤OddWideShore.Weak.ceiling m := by
  have lo:=D.lo
  have hi:=D.hi
  by_contra! big
  have bad:=stepBound D A (by omega) (by
    unfold OddWideShore.Weak.ceiling at big
    split_ifs at big <;>omega)
  omega

theorem Seed.outside_cap (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤2*m-4)
    (d : Nat) (high : ∀ x∈A.rest,(colourGraph colour sym blue).degreeIn (pool A.sides) x≤d+1) :
    (colourGraph colour sym blue).edgeCount ≤
      (colourGraph colour sym blue).edgeCountIn (pool A.sides) +
      A.rest.length+d*(pool A.more).length+
      (colourGraph colour sym blue).edgeCountIn A.rest := by
  let B:=A.next D small
  let H:=colourGraph colour sym blue
  have split := A.more_part D small
  have ext (x) (hx : x∈pool A.more) : x∈A.rest :=
    split.mem_iff.mp (List.mem_append_left _ hx)
  have total := (split.map (H.degreeIn (pool A.sides))).sum_eq
  rw [List.map_append,List.sum_append] at total
  have rows := OddEarBudget.sum_cap (H.degreeIn (pool A.sides)) (pool A.more) (d+1)
    (fun x hx=>high x (ext x hx))
  rw [Nat.add_mul,Nat.one_mul] at rows
  have others := OddEarBudget.sum_cap (H.degreeIn (pool A.sides)) B.rest 1
    (fun x hx=>A.simple D small x hx)
  have count := H.edgeCountIn_perm (exterior_partition A.sides A.once)
  rw [H.edgeCountIn_finRange,H.edgeCountIn_append,CutEdgeBudget.cross_symmetric] at count
  have lengths:=split.length_eq
  rw [List.length_append] at lengths
  change H.edgeCount≤H.edgeCountIn (pool A.sides)+A.rest.length+d*(pool A.more).length+
    H.edgeCountIn A.rest
  change H.edgeCountIn (pool A.sides)+H.edgeCountIn A.rest+
    (A.rest.map (H.degreeIn (pool A.sides))).sum=H.edgeCount at count
  unfold B at others
  omega


theorem Seed.intermediate (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤2*m-4)
    (high : ∀ x∈A.rest,(colourGraph colour sym blue).degreeIn (pool A.sides) x≤price m A.order) :
    let B := A.next D small
    let q := (pool A.more).length
    (colourGraph colour sym blue).edgeCountIn (pool B.sides) ≤
      A.order*A.order/4+q*q/4+price m A.order*q ∧
    ∀ x∈B.rest,(colourGraph colour sym blue).degreeIn (pool B.sides) x≤q+1 := by
  let B:=A.next D small
  let H:=colourGraph colour sym blue
  have inc (i) (x) (hx : x∈A.more i) : x∈B.sides i := List.mem_append_right _ hx
  have fresh (x) (hx : x∈pool A.more) : x∈A.rest :=
    (A.more_part D small).mem_iff.mp (List.mem_append_left _ hx)
  have rows := OddEarBudget.sum_cap (H.degreeIn (pool A.sides)) (pool A.more) (price m A.order)
    (fun x hx=>high x (fresh _ hx))
  have old : H.edgeCountIn (pool A.sides) ≤ A.order*A.order/4 := cut_bound _ A.independent sym
  have extra := cut_bound (blue:=blue) A.more
    (fun i x hx y hy=>B.independent i x (inc i x hx) y (inc i y hy)) sym
  constructor
  · rw [H.edgeCountIn_perm (A.permute D small),H.edgeCountIn_append]
    unfold H at *
    omega
  intro x hx
  have low := A.simple D small x hx
  have few : H.degreeIn (pool A.more) x≤(pool A.more).length := List.countP_le_length
  have rewrite : H.degreeIn (pool B.sides) x =
      H.degreeIn (pool A.more) x+H.degreeIn (pool A.sides) x := by
    unfold Graph.degreeIn
    rw [←List.countP_append]
    exact (A.permute D small).countP_eq _
  exact rewrite.trans_le (Nat.add_le_add few low)

def extCap (m k r : Nat) := OddEarBudget.loss r (2*m-k)

theorem Seed.bound (A : Seed colour blue k) (D : Data colour sym blue)
    (enough : 4*m+1≤A.order) (stage : k=4 ∨ k=6) :
    (colourGraph colour sym blue).edgeCountIn A.rest≤extCap m k (8*m+1-A.order) ∧
      A.order≤6*m+k := by
  have hi:=D.hi
  have lo:=D.lo
  obtain ⟨p,a,b,c⟩ := A.deficit D (by omega)
  have length:=A.size
  have cmp:=Nat.choose_le_choose 2
    (show A.rest.length-(p+1)≤A.rest.length-(2*m-k+1) by omega)
  refine ⟨c.trans ?_,by omega⟩
  rw [show 8*m+1-A.order=A.rest.length by omega,extCap]
  unfold OddEarBudget.loss
  omega

def fee (m s q : Nat) :=
  let n:=8*m+1
  let hi:=OddWideShore.Weak.ceiling m
  min (s*s/4+(n-s)+(price m s-1)*q+extCap m 4 (n-s))
    (s*s/4+q*q/4+price m s*q+(n-(s+q))+q*(hi-(s+q))+extCap m 6 (n-(s+q)))

set_option maxHeartbeats 12000000 in
private theorem numbers : ∀ z : Fin 6,∀ p : Fin 34,∀ q : Fin 37,
    let m:=z.val+10
    let s:=4*m+1+p.val
    s≤6*m+4 → s+q.val≤OddWideShore.Weak.ceiling m →
    fee m s q.val<useful m := by decide +kernel

theorem impossible (A : Seed colour blue 4) (D : Data colour sym blue)
    (large : 4*m+1≤A.order)
    (high : ∀ x∈A.rest,(colourGraph colour sym blue).degreeIn (pool A.sides) x≤price m A.order) : False := by
  have low:=D.lo
  have hi:=D.hi
  let H:=colourGraph colour sym blue
  let B:=A.next D (by omega)
  let q:=(pool A.more).length
  let u:=(pool B.more).length
  have step : B.order=A.order+q := A.step D _
  have step' : (B.next D (by omega)).order=B.order+u := B.step D _
  have top : B.order≤OddWideShore.Weak.ceiling m := B.upper D (by decide)
  have top' := (B.next D (by omega)).upper D (by decide)
  obtain ⟨ra,upper⟩ := A.bound D large (Or.inl rfl)
  have rb := (B.bound D (by omega) (Or.inr rfl)).1
  have qBound : q<37 := by unfold OddWideShore.Weak.ceiling at top;split_ifs at top<;>omega
  have limit := numbers ⟨m-10,by omega⟩ ⟨A.order-(4*m+1),by omega⟩ ⟨q,qBound⟩
  dsimp only at limit
  rw [show m-10+10=m by omega,show 4*m+1+(A.order-(4*m+1))=A.order by omega] at limit
  have due:=limit upper (by omega)
  have pos : 1≤price m A.order := by unfold price;omega
  have left := A.outside_cap D (by omega) (price m A.order-1)
    (by rw [Nat.sub_add_cancel pos];exact high)
  have start : H.edgeCountIn (pool A.sides)≤A.order*A.order/4 := cut_bound _ A.independent sym
  change H.edgeCountIn B.rest≤extCap m 6 (8*m+1-B.order) at rb
  have inner := A.intermediate D (by omega) high
  have right := B.outside_cap D (by omega) q inner.2
  have Bcost : H.edgeCountIn (pool B.sides)≤A.order*A.order/4+q*q/4+price m A.order*q := inner.1
  have product : q*u≤q*(OddWideShore.Weak.ceiling m-B.order) := Nat.mul_le_mul_left _ (by omega)
  have budget : H.edgeCount≤fee m A.order q := by
    have a:=A.size
    have b:=B.size
    unfold fee
    dsimp only
    rw [←step]
    apply le_min
    · unfold q H at *;omega
    change H.edgeCount≤H.edgeCountIn (pool B.sides)+B.rest.length+q*u+
      H.edgeCountIn B.rest at right
    unfold H at *
    omega
  exact Nat.not_lt_of_ge (D.dense.trans budget) due

#print axioms impossible
end Erdos556External.OddWideLayer
