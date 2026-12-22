module
import all C24ShortSegment
import all ShortSeparatedFan
import all C24WindowPacking
import all C22ProfileTables

namespace Erdos556External.C22ShortFans
open SimpleGraph Erdos556.OddWindows TwoPathExtension PathExtension
open ShortExteriorSplice (ExtendsBy)
open scoped Classical
set_option autoImplicit false
universe u

abbrev pt {V : Type u} {p : Nat} {edge : V→V→Prop} (P : Path edge (p+1))
    (i : Nat) (bound : i ≤ p) : V := P.vertex ⟨i,by omega⟩

private theorem distinct_points {V : Type u} {p : Nat} {edge : V→V→Prop}
    (P : Path edge (p+1)) {a b : Nat} (ha : a ≤ p) (hb : b ≤ p) (different : a≠b) :
    pt P a ha≠pt P b hb :=
  fun eq=>different (congrArg Fin.val (P.injective eq))

theorem both_fans {V : Type u} {p i : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (roof : i+3 ≤ p) (x y : Outside P)
    (x0 : G.Adj (pt P i (by omega)) x.val) (x2 : G.Adj x.val (pt P (i+2) (by omega)))
    (y1 : G.Adj (pt P (i+1) (by omega)) y.val) (y3 : G.Adj y.val (pt P (i+3) roof)) :
    ExtendsBy P 6 := by
  classical
  by_cases same : x=y
  · subst y
    obtain ⟨d,lo,hi,Q,first,last⟩ := CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
      P x.val x.property ⟨i,by omega⟩ ⟨i+1,by omega⟩ rfl x0.symm y1.symm
    exact ⟨d,lo,by omega,Q,first,last⟩
  have diff : x.val≠y.val := fun eq=>same (Subtype.ext eq)
  let a := pt P i (by omega)
  let b := pt P (i+1) (by omega)
  let c := pt P (i+2) (by omega)
  let d := pt P (i+3) roof
  have path : Erdos556Splices.Simple G.Adj [a,x.val,c,b,y.val,d] := by
    refine ⟨?_,.cons x0 (.cons x2 (.cons (P.step ⟨i+1,by omega⟩).symm
      (.cons y1 (.cons y3 (.single _)))))⟩
    have ac : a≠c := distinct_points P (by omega) (by omega) (by omega)
    have ab : a≠b := distinct_points P (by omega) (by omega) (by omega)
    have ad : a≠d := distinct_points P (by omega) (by omega) (by omega)
    have cb : c≠b := distinct_points P (by omega) (by omega) (by omega)
    have cd : c≠d := distinct_points P (by omega) (by omega) (by omega)
    have bd : b≠d := distinct_points P (by omega) (by omega) (by omega)
    simp [List.nodup_cons,ac,ab,ad,cb,cd,bd,diff,
      x.property,y.property,fun k=>(x.property k).symm,fun k=>(y.property k).symm,
      a,b,c,d,pt]
  apply C24ShortSegment.extend_of_list P ⟨i,by omega⟩ ⟨i+3,by omega⟩
    [a,x.val,c,b,y.val,d] (s:=5) (by change i < i+3;omega) (by change i+3 < i+5;omega)
    (by change i+5 ≤ i+3+6;omega) path rfl rfl rfl
  intro v mem ha hd k outside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (ha rfl).elim
  · exact x.property k
  · exact distinct_points P (by have h:=k.isLt;omega) (by omega) (by
      change k.val ≤ i ∨ i+3 ≤ k.val at outside
      omega)
  · exact distinct_points P (by have h:=k.isLt;omega) (by omega) (by
      change k.val ≤ i ∨ i+3 ≤ k.val at outside
      omega)
  · exact y.property k
  exact (hd rfl).elim


#print axioms both_fans
end Erdos556External.C22ShortFans

namespace Erdos556External.C22ShortGeometry
open SimpleGraph TwoPathExtension
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u

theorem mid {V : Type u} (H : SimpleGraph V)
    (conn : H.Preconnected) (x y : V) (far : 6≤H.dist x y) :
    ∃ z, H.dist x z=3 ∧ H.dist z y+3=H.dist x y := by
  obtain ⟨W,len⟩ := (conn x y).exists_walk_length_eq_dist
  let z := W.getVert 3
  have a : H.dist x z=3 := ShortSeparatedFan.on_geodesic W len 3 (by omega)
  have b := H.dist_le (W.drop 3)
  rw [Walk.drop_length] at b
  change H.dist z y≤W.length-3 at b
  have bound := ShortOutsidePacking.triangle (conn x z) (conn z y)
  exact ⟨z,a,by omega⟩

theorem pack4 {V : Type u} [Fintype V] (H : SimpleGraph V)
    (x y z w : V) (dx dy dz dw : Nat)
    (min_x : dx ≤ degree H.Adj x)
    (min_y : dy ≤ degree H.Adj y)
    (min_z : dz ≤ degree H.Adj z)
    (min_w : dw ≤ degree H.Adj w)
    (far_xy : 3 ≤ H.dist x y)
    (far_xz : 3 ≤ H.dist x z)
    (far_xw : 3 ≤ H.dist x w)
    (far_yz : 3 ≤ H.dist y z)
    (far_yw : 3 ≤ H.dist y w)
    (far_zw : 3 ≤ H.dist z w)
    : dx+dy+dz+dw+4 ≤ Fintype.card V := by
  classical
  let center (m : Fin 4) : V := if m=0 then x else if m=1 then y else if m=2 then z else w
  let cost (m : Fin 4) : Nat := if m=0 then dx else if m=1 then dy else if m=2 then dz else dw
  have lower : ∀ m,cost m ≤ degree H.Adj (center m) := by
    intro m
    fin_cases m
    · exact min_x
    · exact min_y
    · exact min_z
    · exact min_w
  have apart : ∀ m n,m≠n → 3 ≤ H.dist (center m) (center n) := by
    intro m n diff
    fin_cases m <;> fin_cases n <;> first
    | exact (diff rfl).elim
    | exact far_xy
    | exact far_xz
    | exact far_xw
    | exact far_yz
    | exact far_yw
    | exact far_zw
    | exact (SimpleGraph.dist_comm ▸ far_xy)
    | exact (SimpleGraph.dist_comm ▸ far_xz)
    | exact (SimpleGraph.dist_comm ▸ far_xw)
    | exact (SimpleGraph.dist_comm ▸ far_yz)
    | exact (SimpleGraph.dist_comm ▸ far_yw)
    | exact (SimpleGraph.dist_comm ▸ far_zw)
  have total := C24WindowPacking.weighted H center cost lower apart
  have sum : (∑ m : Fin 4,(cost m+1)) = dx+dy+dz+dw+4 := by
    rw [show (Finset.univ : Finset (Fin 4))={0,1,2,3} by decide,
      Finset.sum_insert (by decide : (0:Fin 4)∉({1,2,3}:Finset (Fin 4))),
      Finset.sum_insert (by decide : (1:Fin 4)∉({2,3}:Finset (Fin 4))),
      Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),
      Finset.sum_singleton]
    norm_num [cost]
    omega
  rwa [sum] at total

theorem pack5 {V : Type u} [Fintype V] (H : SimpleGraph V)
    (x y z w v : V) (dx dy dz dw dv : Nat)
    (min_x : dx ≤ degree H.Adj x)
    (min_y : dy ≤ degree H.Adj y)
    (min_z : dz ≤ degree H.Adj z)
    (min_w : dw ≤ degree H.Adj w)
    (min_v : dv ≤ degree H.Adj v)
    (far_xy : 3 ≤ H.dist x y)
    (far_xz : 3 ≤ H.dist x z)
    (far_xw : 3 ≤ H.dist x w)
    (far_xv : 3 ≤ H.dist x v)
    (far_yz : 3 ≤ H.dist y z)
    (far_yw : 3 ≤ H.dist y w)
    (far_yv : 3 ≤ H.dist y v)
    (far_zw : 3 ≤ H.dist z w)
    (far_zv : 3 ≤ H.dist z v)
    (far_wv : 3 ≤ H.dist w v)
    : dx+dy+dz+dw+dv+5 ≤ Fintype.card V := by
  classical
  let center (m : Fin 5) : V := if m=0 then x else if m=1 then y else if m=2 then z else if m=3 then w else v
  let cost (m : Fin 5) : Nat := if m=0 then dx else if m=1 then dy else if m=2 then dz else if m=3 then dw else dv
  have lower : ∀ m,cost m ≤ degree H.Adj (center m) := by
    intro m
    fin_cases m
    · exact min_x
    · exact min_y
    · exact min_z
    · exact min_w
    · exact min_v
  have apart : ∀ m n,m≠n → 3 ≤ H.dist (center m) (center n) := by
    intro m n diff
    fin_cases m <;> fin_cases n <;> first
    | exact (diff rfl).elim
    | exact far_xy
    | exact far_xz
    | exact far_xw
    | exact far_xv
    | exact far_yz
    | exact far_yw
    | exact far_yv
    | exact far_zw
    | exact far_zv
    | exact far_wv
    | exact (SimpleGraph.dist_comm ▸ far_xy)
    | exact (SimpleGraph.dist_comm ▸ far_xz)
    | exact (SimpleGraph.dist_comm ▸ far_xw)
    | exact (SimpleGraph.dist_comm ▸ far_xv)
    | exact (SimpleGraph.dist_comm ▸ far_yz)
    | exact (SimpleGraph.dist_comm ▸ far_yw)
    | exact (SimpleGraph.dist_comm ▸ far_yv)
    | exact (SimpleGraph.dist_comm ▸ far_zw)
    | exact (SimpleGraph.dist_comm ▸ far_zv)
    | exact (SimpleGraph.dist_comm ▸ far_wv)
  have total := C24WindowPacking.weighted H center cost lower apart
  have sum : (∑ m : Fin 5,(cost m+1)) = dx+dy+dz+dw+dv+5 := by
    rw [show (Finset.univ : Finset (Fin 5))={0,1,2,3,4} by decide,
      Finset.sum_insert (by decide : (0:Fin 5)∉({1,2,3,4}:Finset (Fin 5))),
      Finset.sum_insert (by decide : (1:Fin 5)∉({2,3,4}:Finset (Fin 5))),
      Finset.sum_insert (by decide : (2:Fin 5)∉({3,4}:Finset (Fin 5))),
      Finset.sum_insert (by decide : (3:Fin 5)∉({4}:Finset (Fin 5))),
      Finset.sum_singleton]
    norm_num [cost]
    omega
  rwa [sum] at total

#print axioms mid
#print axioms pack4
#print axioms pack5
end Erdos556External.C22ShortGeometry

namespace Erdos556External.C22ShortNumbers
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

def endpoint (p : Nat) : Nat := max (if p≤11 then 1 else 2) (p-11)

def viable (p i d j : Nat) : Prop :=
  j ≤ p ∧ ((j+d+1 < i ∨ i+d+1 < j) ∨
    (d ≠ 3 ∧ (j=i ∨ (j+(21-p)< i+d+2 ∧ i+(21-p)< j+d+2))))

instance (p i d j : Nat) : Decidable (viable p i d j) := by unfold viable;infer_instance

def nearby (p i d : Nat) : Finset (Fin 8) :=
  Finset.univ.filter fun a=>viable p i d (2*a.val) ∨ viable p i d (2*a.val+1)

def base (p : Nat) := (p-3)/2

theorem short_prices : ∀ pp : Fin 13,
    let p := pp.val+3
    2*(endpoint p)+4+(p+2)/2 ≤ p+5 ∧
    2*5+3*((p+2)/2) ≤ 16+p+6 ∧
    ∀ t : Fin 4,let i := base p+t.val
      (nearby p i 3).card ≤ 4 ∧ (∀ r : Fin 3,(nearby p i (6+r.val)).card ≤ endpoint p) := by
  decide +kernel

theorem bounds {p i : Nat} (low : 3 ≤ p) (high : p ≤ 15)
    (start : base p ≤ i) (finish : i ≤ base p+3) :
    2*(endpoint p)+4+(p+2)/2 ≤ p+5 ∧
    2*5+3*((p+2)/2) ≤ 16+p+6 ∧
    (nearby p i 3).card ≤ 4 ∧ (∀ d : Nat,6 ≤ d → d ≤ 8 → (nearby p i d).card ≤ endpoint p) := by
  have prices := short_prices ⟨p-3,by omega⟩
  simp only [show p-3+3=p by omega] at prices
  have pair := prices.2.2 ⟨i-base p,by omega⟩
  simp only [show base p+(i-base p)=i by omega] at pair
  refine ⟨prices.1,prices.2.1,pair.1,?_⟩
  intro d lower upper
  have result := pair.2 ⟨d-6,by omega⟩
  simpa only [show 6+(d-6)=d by omega] using result

#print axioms bounds
end Erdos556External.C22ShortNumbers

namespace Erdos556External.C22ShortContacts
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open C22ShortNumbers
open ShortExteriorSplice (ExtendsBy)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
universe u

theorem forbidden {V : Type u} {p d : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1))
    (connected : (GraphPathComponents.outsideGraph G P).Preconnected)
    (absent : ¬ExtendsBy P (21-p)) (x y : Outside P)
    (i j : Fin (p+1))
    (dist : (GraphPathComponents.outsideGraph G P).dist x y=d)
    (first : G.Adj (P.vertex i) x.val) (second : G.Adj (P.vertex j) y.val)
    (distinct : i.val≠j.val) (close1 : i.val ≤ j.val+d+1)
    (close2 : j.val ≤ i.val+d+1)
    (gain : i.val+d+2 ≤ j.val+(21-p) ∨ j.val+d+2 ≤ i.val+(21-p)) : False := by
  let H := GraphPathComponents.outsideGraph G P
  by_cases smaller : i.val < j.val
  · obtain ⟨W,len⟩ := (connected x y).exists_walk_length_eq_dist
    change W.length=H.dist x y at len
    change H.dist x y=d at dist
    exact absent (ShortExteriorSplice.insert_between G P i j smaller W (by omega)
      (by omega) (W.isPath_of_length_eq_dist len) first second.symm)
  obtain ⟨W,len⟩ := (connected y x).exists_walk_length_eq_dist
  have short : H.dist y x=d := by rw [SimpleGraph.dist_comm];exact dist
  change W.length=H.dist y x at len
  exact absent (ShortExteriorSplice.insert_between G P j i (by omega) W (by omega)
    (by omega) (W.isPath_of_length_eq_dist len) second first.symm)

theorem cap {V : Type u} {p d : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (upper : p ≤ 15)
    (connected : (GraphPathComponents.outsideGraph G P).Preconnected)
    (absent : ¬ExtendsBy P (21-p))
    (x y : Outside P) (i : Fin (p+1))
    (dist : (GraphPathComponents.outsideGraph G P).dist x y=d)
    (first : G.Adj (P.vertex i) x.val) (B : Finset (Fin 8)) (allPairs : nearby p i.val d ⊆ B)
    (exceptAt : d=3 → G.Adj (P.vertex i) y.val → (⟨i.val/2,by have h:=i.isLt;omega⟩ : Fin 8) ∈ B) :
    PathDoubleSweep.contacts P y.val ≤ B.card := by
  classical
  let A := {j // G.Adj y.val (P.vertex j)}
  have belongs (j : A) (safe : d=3 → i≠j.val) : viable p i.val d j.val.val := by
    have isLt := j.val.isLt
    refine ⟨by omega,?_⟩
    by_cases right : i.val+d+1 < j.val.val
    · exact .inl (.inr right)
    by_cases left : j.val.val+d+1 < i.val
    · exact .inl (.inl left)
    apply Or.inr
    by_cases eq : i.val=j.val.val
    · exact ⟨fun heq=>safe heq (Fin.ext eq),.inl eq.symm⟩
    have rule := forbidden G P connected absent x y i j.val dist first j.property.symm eq
      (by omega) (by omega)
    have one : j.val.val+(21-p)< i.val+d+2 :=
      Nat.lt_of_not_ge (fun e=>rule (.inl e))
    have two : i.val+(21-p)< j.val.val+d+2 :=
      Nat.lt_of_not_ge (fun e=>rule (.inr e))
    exact ⟨by omega,.inr ⟨one,two⟩⟩
  let send (a : A) : ↥B :=
    ⟨⟨a.val.val/2,by have h := a.val.isLt;omega⟩,by
      by_cases safe : d=3 → i≠a.val
      · apply allPairs
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        change viable p i.val d (2*(a.val.val/2)) ∨ viable p i.val d (2*(a.val.val/2)+1)
        rcases (show 2*(a.val.val/2)=a.val.val ∨ 2*(a.val.val/2)+1=a.val.val by omega) with h|h
        · exact .inl (by rw [h]; exact belongs a safe)
        exact .inr (by rw [h]; exact belongs a safe)
      obtain ⟨heq,bad⟩ := not_imp.mp safe
      have eq : a.val=i := (not_not.mp bad).symm
      have h := exceptAt heq (eq ▸ a.property.symm)
      exact (show (⟨a.val.val/2,by have h:=a.val.isLt;omega⟩ : Fin 8)=⟨i.val/2,by have h:=i.isLt;omega⟩ by
        apply Fin.ext
        simp only [eq]) ▸ h⟩
  have separate (a b : A) (next : a.val.val+1=b.val.val) : False := by
    obtain ⟨gap,pos,short,Q,fst,lst⟩ :=
      CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) P y.val y.property a.val b.val
        next a.property b.property
    exact absent ⟨gap,pos,by omega,Q,fst,lst⟩
  have inj : Function.Injective send := by
    intro a b eq
    have h := congrArg (fun k : ↥B=>k.val.val) eq
    change a.val.val/2=b.val.val/2 at h
    by_cases same : a.val.val=b.val.val
    · exact Subtype.ext (Fin.ext same)
    exfalso
    by_cases order : a.val.val < b.val.val
    · exact separate a b (by omega)
    exact separate b a (by omega)
  have price := Fintype.card_le_of_injective send inj
  rw [Fintype.card_coe] at price
  exact price

theorem minimum {V : Type u} [Fintype V] (G : SimpleGraph V)
    {p δ : Nat} (P : Path G.Adj (p+1)) (minimum : ∀ v,δ≤degree G.Adj v)
    (x : Outside P) {n : Nat} (cap : PathDoubleSweep.contacts P x.val ≤ n) :
    δ-n ≤ degree (GraphPathComponents.outsideGraph G P).Adj x := by
  have total := degree_split P x.val
  have data := minimum x.val
  change δ-n ≤ outsideContacts P x.val
  omega

#print axioms cap
#print axioms forbidden
#print axioms minimum
end Erdos556External.C22ShortContacts

namespace Erdos556External.C22ShortTriple
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open C22ShortNumbers
open ShortExteriorSplice (ExtendsBy)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u

def Origin {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (x : Outside P) (i : Fin (p+1)) : Prop :=
  base p ≤ i.val ∧ i.val ≤ base p+3 ∧ G.Adj (P.vertex i) x.val

theorem select {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (lower : 3 ≤ p) (upper : p ≤ 15)
    (connected : (GraphPathComponents.outsideGraph G P).Preconnected)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : p<δ)
    (absent : ¬ExtendsBy P (21-p)) :
    let H := GraphPathComponents.outsideGraph G P
    ∃ (x y z : Outside P) (i j k : Fin (p+1)), Origin G P x i ∧ Origin G P y j ∧ Origin G P z k ∧
      i.val< j.val ∧ j.val< k.val ∧ 6≤H.dist x y ∧ 6≤H.dist x z ∧ 6≤H.dist y z := by
  classical
  let H := GraphPathComponents.outsideGraph G P
  let t := base p
  have roof : t+3≤p := by unfold t base;omega
  have slot (i : Fin (p+1)) (early : t≤ i.val) (late : i.val≤t+3) : ∃ x, Origin G P x i := by
    have m := minimum (P.vertex i)
    have split := degree_split P (P.vertex i)
    have cap := contacts_at_vertex_bound (fun _ e=>G.irrefl e) P i
    have positive : 0<Fintype.card {x : Outside P // G.Adj (P.vertex i) x.val} := by
      change 0<outsideContacts P (P.vertex i)
      omega
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp positive
    exact ⟨x.val,early,late,x.property⟩
  have far {x y : Outside P} {i j : Fin (p+1)} (a : Origin G P x i) (b : Origin G P y j)
      (close : j.val=i.val+1 ∨ j.val=i.val+2 ∧ x≠y) : 6≤H.dist x y := by
    by_contra! short
    have step : i.val< j.val ∧ j.val≤ i.val+H.dist x y+1 := by
      rcases close with unit|⟨two,diff⟩
      · omega
      have positive : 0<H.dist x y := by
        obtain ⟨W,len⟩ := (connected x y).exists_walk_length_eq_dist
        change W.length=H.dist x y at len
        by_contra! small
        exact diff (W.eq_of_length_eq_zero (by omega))
      omega
    exact C22ShortContacts.forbidden G P connected absent x y i j (d:=H.dist x y)
      rfl a.2.2 b.2.2 (by omega) (by omega) step.2 (by omega)
  let i : Fin (p+1) := ⟨t,by omega⟩
  let j : Fin (p+1) := ⟨t+1,by omega⟩
  let k : Fin (p+1) := ⟨t+2,by omega⟩
  let l : Fin (p+1) := ⟨t+3,by omega⟩
  obtain ⟨x,a⟩ := slot i (by exact Nat.le_refl _) (by dsimp [i];omega)
  obtain ⟨y,b⟩ := slot j (by dsimp [j];omega) (by dsimp [j];omega)
  obtain ⟨z,c⟩ := slot k (by dsimp [k];omega) (by dsimp [k];omega)
  obtain ⟨w,d⟩ := slot l (by dsimp [l];omega) (by dsimp [l];omega)
  by_cases same : x=z
  · by_cases eq : y=w
    · subst z
      subst w
      obtain ⟨r,lo,hi,R,first,last⟩ := C22ShortFans.both_fans G P roof x y
        a.2.2 c.2.2.symm b.2.2 d.2.2.symm
      exact (absent ⟨r,lo,by omega,R,first,last⟩).elim
    exact ⟨y,z,w,j,k,l,b,c,d,Nat.lt_succ_self _,Nat.lt_succ_self _,
      far b c (.inl rfl),far b d (.inr ⟨rfl,eq⟩),far c d (.inl rfl)⟩
  exact ⟨x,y,z,i,j,k,a,b,c,Nat.lt_succ_self _,Nat.lt_succ_self _,
    far a b (.inl rfl),far a c (.inr ⟨rfl,same⟩),far b c (.inl rfl)⟩

#print axioms select
end Erdos556External.C22ShortTriple

/-!
If a three-term subsequence of exterior contacts is separated by at least
six, take an interior point of an exterior geodesic at distance three.
When a pair has distance at most eight, the remaining contact of the
geodesic prevents an attachment at the first path index. When all three
distances are at least nine, take two interior points. The closed balls
about all chosen vertices are pairwise disjoint in the exterior graph.
-/
namespace Erdos556External.C22ShortPacking
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open C22ShortNumbers C22ShortGeometry C22ShortTriple
open ShortExteriorSplice (ExtendsBy)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u

theorem short_pair {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (lower : 3 ≤ p) (upper : p ≤ 15)
    (connected : (GraphPathComponents.outsideGraph G P).Preconnected)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (dense : Fintype.card V+1 ≤ 4*δ)
    (absent : ¬ExtendsBy P (21-p)) :
    let H := GraphPathComponents.outsideGraph G P
    ∀ (x y z : Outside P) (i j : Fin (p+1)), Origin G P x i → Origin G P y j →
      i.val < j.val → 6≤H.dist x y → 6≤H.dist x z → 6≤H.dist y z → H.dist x y ≤ 8 → False := by
  classical
  let H := GraphPathComponents.outsideGraph G P
  intro _ x y z i j first second order xy xz yz short
  change 6≤H.dist x y at xy
  change 6≤H.dist x z at xz
  change 6≤H.dist y z at yz
  change H.dist x y≤8 at short
  obtain ⟨w,xw,wy⟩ := mid H connected x y xy
  have wz : 3≤H.dist w z := by
    have h := ShortOutsidePacking.triangle (connected x w) (connected w z)
    change H.dist x z ≤ H.dist x w + H.dist w z at h
    omega
  have noMatch (edge : G.Adj (P.vertex i) w.val) : False := by
    have left := first.1
    have right := second.2.1
    exact C22ShortContacts.forbidden G P connected absent w y i j (d:=H.dist w y)
      rfl edge second.2.2 (by omega) (by omega) (by omega) (by omega)
  have prices := bounds lower upper first.1 first.2.1
  have pricesY := bounds lower upper second.1 second.2.1
  have countW : PathDoubleSweep.contacts P w.val ≤ 4 :=
    (C22ShortContacts.cap G P upper connected absent x w i xw first.2.2 _ (by exact Finset.Subset.refl _)
      (fun _ edge => False.elim (noMatch edge))).trans prices.2.2.1
  have countY : PathDoubleSweep.contacts P y.val ≤ endpoint p :=
    (C22ShortContacts.cap G P upper connected absent x y i (d:=H.dist x y) rfl
      first.2.2 _ (by exact Finset.Subset.refl _) (by intro h;omega)).trans
        (prices.2.2.2 _ xy short)
  have yx : H.dist y x=H.dist x y := SimpleGraph.dist_comm
  have countX : PathDoubleSweep.contacts P x.val ≤ endpoint p :=
    (C22ShortContacts.cap G P upper connected absent y x j yx second.2.2 _
      (by exact Finset.Subset.refl _) (by intro h;omega)).trans (pricesY.2.2.2 _ xy short)
  have noExtends : ¬Extends P := by
    rintro ⟨d,positive,small,Q,head,tail⟩
    exact absent ⟨d,positive,by omega,Q,head,tail⟩
  have countZ : PathDoubleSweep.contacts P z.val ≤ (p+2)/2 := by
    have h := BicycleLengthBound.contacts_sparse G P noExtends z.val z.property
    omega
  have yw : H.dist y w=H.dist w y := SimpleGraph.dist_comm
  have zw : H.dist z w=H.dist w z := SimpleGraph.dist_comm
  have packed := pack4 H x y z w _ _ _ _
    (C22ShortContacts.minimum G P minimum x countX)
    (C22ShortContacts.minimum G P minimum y countY)
    (C22ShortContacts.minimum G P minimum z countZ)
    (C22ShortContacts.minimum G P minimum w countW)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have physical := card_outside P
  have arithmetic := prices.1
  omega

theorem long_pairs {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (lower : 3 ≤ p) (upper : p ≤ 15)
    (connected : (GraphPathComponents.outsideGraph G P).Preconnected)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : 16≤δ)
    (dense : Fintype.card V+1 ≤ 4*δ)
    (absent : ¬ExtendsBy P (21-p)) :
    let H := GraphPathComponents.outsideGraph G P
    ∀ (x y z : Outside P) (i j : Fin (p+1)), Origin G P x i → Origin G P y j →
      9≤H.dist x y → 9≤H.dist x z → 9≤H.dist y z → False := by
  classical
  let H := GraphPathComponents.outsideGraph G P
  intro _ x y z i j first second xy xz yz
  change 9≤H.dist x y at xy
  change 9≤H.dist x z at xz
  change 9≤H.dist y z at yz
  have yx : H.dist y x=H.dist x y := SimpleGraph.dist_comm
  obtain ⟨w,xw,wy⟩ := mid H connected x y (by omega)
  obtain ⟨v,yv,vx⟩ := mid H connected y x (by omega)
  have tri (a b c : Outside P) : H.dist a c ≤ H.dist a b + H.dist b c :=
    ShortOutsidePacking.triangle (connected a b) (connected b c)
  have wv : 3≤H.dist w v := by
    have h := tri w v y
    have e : H.dist v y=H.dist y v := SimpleGraph.dist_comm
    omega
  have wz : 3≤H.dist w z := by
    have h := tri x w z
    omega
  have vz : 3≤H.dist v z := by
    have h := tri y v z
    omega
  have count (a b : Outside P) (u : Fin (p+1)) (start : Origin G P a u) (dist : H.dist a b=3) :
      PathDoubleSweep.contacts P b.val ≤ 5 := by
    let t : Fin 8 := ⟨u.val/2,by have h:=u.isLt;omega⟩
    let U := nearby p u.val 3
    have cost : U.card ≤ 4 := (bounds lower upper start.1 start.2.1).2.2.1
    have price := C22ShortContacts.cap G P upper connected absent a b u dist start.2.2
      (insert t U) (Finset.subset_insert _ _) (fun _ _=>Finset.mem_insert_self _ _)
    have sum := Finset.card_insert_le t U
    omega
  have noExtends : ¬Extends P := by
    rintro ⟨d,positive,small,Q,head,tail⟩
    exact absent ⟨d,positive,by omega,Q,head,tail⟩
  have ordinary (a : Outside P) : δ-(p+2)/2 ≤ degree H.Adj a :=
    C22ShortContacts.minimum G P minimum a
      (by have h:=BicycleLengthBound.contacts_sparse G P noExtends a.val a.property;omega)
  have xv : H.dist x v=H.dist v x := SimpleGraph.dist_comm
  have yw : H.dist y w=H.dist w y := SimpleGraph.dist_comm
  have zw : H.dist z w=H.dist w z := SimpleGraph.dist_comm
  have zv : H.dist z v=H.dist v z := SimpleGraph.dist_comm
  have packed := pack5 H x y z w v _ _ _ _ _ (ordinary x) (ordinary y) (ordinary z)
    (C22ShortContacts.minimum G P minimum w (count x w i first xw))
    (C22ShortContacts.minimum G P minimum v (count y v j second yv))
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have physical := card_outside P
  have arithmetic := (bounds lower upper first.1 first.2.1).2.1
  omega

#print axioms short_pair
#print axioms long_pairs
end Erdos556External.C22ShortPacking

namespace Erdos556External.C22ShortAdvance
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open C22ProfileTables ShortExteriorSplice
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768
universe u

theorem grow {V : Type u} [Fintype V] {p δ k : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤TwoPathExtension.degree G.Adj v) (stock : 16≤δ)
    (network : ∀ D : Set V,D.ncard < k → (G.induce Dᶜ).Connected) (links : 9≤k)
    (dense : Fintype.card V+1 ≤ 4*δ)
    (P : Path G.Adj (p+1)) (long : 3≤p) (short : p≤15) : ExtendsBy P (21-p) := by
  classical
  by_contra absent
  let H := GraphPathComponents.outsideGraph G P
  have room : Nat.card (Outside P)<6*(δ-(p+2)/2+1) := by
    have card := card_outside P
    rw [Nat.card_eq_fintype_card]
    omega
  have connected : H.Preconnected := (ShortExteriorConnectivity.extend_or_preconnected
    G P network (by omega) minimum room).resolve_left (by
      rintro ⟨d,positive,small,Q,first,last⟩
      exact absent ⟨d,positive,by omega,Q,first,last⟩)
  obtain ⟨x,y,z,i,j,l,a,b,c,ij,jl,xy,xz,yz⟩ := C22ShortTriple.select
    G P long short connected minimum (by omega) absent
  change 6≤H.dist x y at xy
  change 6≤H.dist x z at xz
  change 6≤H.dist y z at yz
  have zx : H.dist z x=H.dist x z := SimpleGraph.dist_comm
  have yx : H.dist y x=H.dist x y := SimpleGraph.dist_comm
  have zy : H.dist z y=H.dist y z := SimpleGraph.dist_comm
  have exclude := C22ShortPacking.short_pair G P long short connected minimum dense absent
  have farXY : 9≤H.dist x y := Nat.lt_of_not_ge (exclude x y z i j a b ij xy xz yz)
  have farXZ : 9≤H.dist x z := Nat.lt_of_not_ge (exclude x z y i l a c
    (Nat.lt_trans ij jl) xz xy (show 6≤H.dist z y by omega))
  have farYZ : 9≤H.dist y z := Nat.lt_of_not_ge (exclude y z x j l b c jl yz
    (show 6≤H.dist y x by omega) (show 6≤H.dist z x by omega))
  exact C22ShortPacking.long_pairs G P long short connected minimum stock dense absent
    x y z i j a b farXY farXZ farYZ

theorem advance {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V) (s : Fin 86)
    (later : 44≤s.val) (size : Fintype.card V=s.val-1)
    (minimum : ∀ x,C22ProfileTables.degree s.val-1≤TwoPathExtension.degree G.Adj x)
    (network : ∀ D : Set V,D.ncard<links s.val-1 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (long : 3≤p) (short : p≤15) : ExtendsBy P (21-p) := by
  have check : ∀ i : Fin 86,44≤ i.val →
      16≤C22ProfileTables.degree i.val-1 ∧ 9≤links i.val-1 ∧
      i.val≤4*(C22ProfileTables.degree i.val-1) := by decide +kernel
  obtain ⟨stock,k,density⟩ := check s later
  exact grow G minimum stock network k (by omega) P long short

#print axioms grow
#print axioms advance
end Erdos556External.C22ShortAdvance
