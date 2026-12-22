module
import all OddWideSeed
import all OddRectangleBook
import all Erdos556External.ActualInitialPaths
namespace Erdos556External.OddWidePaths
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

private theorem pick (H : System R sides d) (stock : 12≤d) {i}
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

theorem three (H : System R sides d) (stock : 12≤d) {i}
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

theorem four (H : System R sides d) (stock : 12≤d) {i}
    (hx : x∈sides i) (hy : y∈sides i) (xy : x≠y)
    (total : (pool sides).length+3≤4*d) (cap : (sides i).length+9≤4*d) :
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
  have big : 12≤T.card := stock.trans (H.degree _ _ hx)
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by omega : 1<T.card)
  obtain ⟨c,hc0⟩ := Finset.card_pos.mp (show 0<((T.erase a).erase b).card by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ab.symm,hb⟩),Finset.card_erase_of_mem ha]
    omega)
  obtain ⟨cb,hc1⟩:=Finset.mem_erase.mp hc0
  obtain ⟨ca,hc⟩:=Finset.mem_erase.mp hc1
  obtain ⟨e,he0⟩ := Finset.card_pos.mp (show 0<(((T.erase a).erase b).erase c).card by
    rw [Finset.card_erase_of_mem hc0,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ab.symm,hb⟩),
      Finset.card_erase_of_mem ha]
    omega)
  obtain ⟨ec,he1⟩:=Finset.mem_erase.mp he0
  obtain ⟨eb,he2⟩:=Finset.mem_erase.mp he1
  obtain ⟨ea,he⟩:=Finset.mem_erase.mp he2
  have old (a) (ha : a∈T) : a∈sides (!i) := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
  let row := fun a=>neighbours R a (sides i) \ {x,y}
  have large (a) (ha : a∈T) : d-2≤(row a).card := by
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
  have bound := (Finset.card_le_card (Finset.union_subset
    (Finset.union_subset (Finset.union_subset (sub a) (sub b)) (sub c)) (sub e))).trans
    (List.toFinset_card_le _)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨sep a e ha he ea.symm,sep b e hb he eb.symm⟩,
        sep c e hc he ec.symm⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨sep a c ha hc ca.symm,sep b c hb hc cb.symm⟩),
    Finset.card_union_of_disjoint (sep a b ha hb ab)] at bound
  have w:=large e he
  have l:=large a ha
  have m:=large b hb
  have n:=large c hc
  omega

def rectangle (d p : Nat) := (p+1)/2*((d-(p+2)/2)*(d-(p+2)/2))

theorem exact_paths {m : Nat} (H : System R sides d) (stock : 12≤d)
    (total : (pool sides).length+3≤4*d)
    (cap : ∀ i,(sides i).length+9≤4*d)
    (budget : ∀ i,∀ p,3≤p → p≤2*m-3 → (missing R sides i).card < rectangle d p) :
    ExactPaths R sides 4 (2*m-1) := by
  intro i j x hx y hy neq k low high par
  have base : ∀ k,3≤k → k≤2*m-1 → parity i j k → Nonempty (Route R (pool sides) k x y) := by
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
      exact Nat.not_lt_of_ge areaBound (budget i (t-2) (by omega) (by omega))
  exact base k (by omega) high par

#print axioms exact_paths
end Erdos556External.OddWidePaths

namespace Erdos556External.OddWideBip
open Erdos556 RamseyC9 OddWideLayer OddWideSeed OddBipRectangles BipartiteLayerTransport
open ActualInitialPaths (sides mem_sides sides_distinct sides_length sides_cover sides_apart)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {m : Nat}
variable {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {blue : Fin 3}
  {xs : List (Fin (8*m+1))} {part : {v : Fin (8*m+1) // v∈xs}→Bool}

theorem ordered (nd : xs.Nodup) (part : {v : Fin (8*m+1) // v∈xs}→Bool)
    (i : Bool) : ((sides xs part i)++(sides xs part (!i))).Perm xs := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
    ⟨sides_distinct _ nd _ _,sides_distinct _ nd _ _,sides_apart _ _ _⟩) nd).mpr
  intro x
  rw [List.mem_append,mem_sides,mem_sides]
  constructor
  · exact fun h=>h.elim (fun e=>e.choose) (fun e=>e.choose)
  intro hx
  by_cases same : part ⟨x,hx⟩=i
  · exact Or.inl ⟨hx,same⟩
  right
  exact ⟨hx,by cases i<;>cases h : part ⟨x,hx⟩<;>simp_all⟩

theorem row (sym : ∀ x y,colour x y=colour y x) (L : List (Fin (8*m+1))) (nd : L.Nodup)
    (x : Fin (8*m+1)) (off : ∀ y∈L,x≠y) :
    (colourGraph colour sym blue).degreeIn L x=(OddBipRectangles.neighbours (fun x y=>colour x y=blue) x L).card := by
  classical
  rw [Graph.degreeIn,List.countP_eq_length_filter,←List.toFinset_card_of_nodup (nd.filter _)]
  congr 1
  ext y
  simp only [OddBipRectangles.neighbours,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,
    Finset.mem_filter]
  exact ⟨fun e=>⟨e.1,e.2.2⟩,fun e=>⟨e.1,off y e.1,e.2⟩⟩

private theorem count {N : Nat} (R : Fin N→Fin N→Prop) (A : Bool→List (Fin N)) (i : Bool) :
    (∑ x∈(A (!i)).toFinset,(OddBipRectangles.neighbours R x (A i)).card)+
      (missing R A i).card=(A (!i)).toFinset.card*(A i).toFinset.card := by
  classical
  let F:=(A (!i)).toFinset ×ˢ (A i).toFinset
  let present:=fun e : Fin N × Fin N=>R e.1 e.2
  have marked : (F.filter present).card=∑ x∈(A (!i)).toFinset,
      (OddBipRectangles.neighbours R x (A i)).card := by
    calc
      _ = ∑ e ∈ F,if present e then 1 else 0 := by rw [←Finset.sum_filter];simp
      _ = _ := by
        unfold F;rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro x _
        unfold OddBipRectangles.neighbours present
        rw [←Finset.sum_filter]
        simp
  have total:=Finset.card_filter_add_card_filter_not (s:=F) present
  rw [marked] at total
  exact total.trans (Finset.card_product _ _)

private theorem neighbour_info {N : Nat} {R : Fin N→Fin N→Prop} {x y} {A : List (Fin N)}
    (h : y∈OddBipRectangles.neighbours R x A) : y∈A ∧ R x y :=
  ⟨List.mem_toFinset.mp (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩

theorem defect (sym : ∀ x y,colour x y=colour y x) (nd : xs.Nodup)
    (part : {v : Fin (8*m+1) // v∈xs}→Bool)
    (stable : ∀ i,∀ x∈sides xs part i,∀ y∈sides xs part i,x≠y→colour x y≠blue) (i : Bool) :
    (colourGraph colour sym blue).edgeCountIn xs+
    (missing (fun x y=>colour x y=blue) (sides xs part) i).card ≤ xs.length*xs.length/4 := by
  classical
  let G:=colourGraph colour sym blue
  let A:=sides xs part
  let R:=fun x y=>colour x y=blue
  have marked : (∑ x∈(A (!i)).toFinset,(OddBipRectangles.neighbours R x (A i)).card)=
      ((A (!i)).map (G.degreeIn (A i))).sum := by
    rw [←List.sum_toFinset _ (sides_distinct _ nd _ _)]
    exact Finset.sum_congr rfl (fun x hx=>(row sym _ (sides_distinct _ nd _ _) x
      (fun y hy=>(sides_apart _ _ i y hy x (List.mem_toFinset.mp hx)).symm)).symm)
  have partition : (A (!i)++A i).Perm xs := List.perm_append_comm.trans (ordered nd part i)
  have split := G.edgeCountIn_perm partition
  have zero j : G.edgeCountIn (A j)=0 := CutEdgeBudget.independent_edges_zero _ _
    (fun x hx y hy hit=>stable j x hx y hy hit.1 hit.2)
  rw [G.edgeCountIn_append,zero,zero,Nat.zero_add,←marked] at split
  have sizes:=partition.length_eq
  rw [List.length_append] at sizes
  have cap:=BalancedCutProduct.product_cap (A (!i)).length (A i).length
  rw [sizes] at cap
  have total:=count R A i
  rw [split,List.toFinset_card_of_nodup (sides_distinct _ nd _ _),
      List.toFinset_card_of_nodup (sides_distinct _ nd _ _)] at total
  exact total.trans_le cap

theorem excluded (D : Data colour sym blue) (nd : xs.Nodup)
    (part : {v : Fin (8*m+1) // v∈xs}→Bool)
    (proper : ∀ x y : {v : Fin (8*m+1) // v∈xs}, (colourGraph colour sym blue).Adj x.val y.val→part x≠part y)
    (d : Nat) (lo : m+5≤d) (size : 4*m+1≤xs.length)
    (order : xs.length+3≤4*d) (minimum : ∀ x∈xs,d≤(colourGraph colour sym blue).degreeIn xs x)
    (dense : ∀ p,3≤p → p≤2*m-3 → xs.length*xs.length/4<(colourGraph colour sym blue).edgeCountIn xs+
      OddWidePaths.rectangle d p) : False := by
  classical
  let G:=colourGraph colour sym blue
  let A:=sides xs part
  let R:=fun x y=>colour x y=blue
  have stable (i) (x) (hx : x∈A i) (y) (hy : y∈A i) (diff : x≠y) : ¬R x y := by
    obtain ⟨xold,xi⟩:= (mem_sides _ _ _ _).mp hx
    obtain ⟨yold,yi⟩:= (mem_sides _ _ _ _).mp hy
    exact fun e=>proper ⟨x,xold⟩ ⟨y,yold⟩ ⟨diff,e⟩ (xi.trans yi.symm)
  have cap (i) : (A i).length≤4*m-4 := D.stable _ (sides_distinct _ nd _ i) (stable i)
  have deg (i) (x) (hx : x∈A i) : d≤(OddBipRectangles.neighbours R x (A (!i))).card := by
    obtain ⟨xold,_⟩:= (mem_sides _ _ _ _).mp hx
    have bound:=minimum x xold
    have rewrite : G.degreeIn xs x=G.degreeIn (A i) x+G.degreeIn (A (!i)) x := by
      unfold Graph.degreeIn
      rw [←List.countP_append]
      exact (ordered nd part i).symm.countP_eq _
    have zero : G.degreeIn (A i) x=0 := List.countP_eq_zero.mpr (fun y hy h=>
      stable i x hx y hy (of_decide_eq_true h).1 (of_decide_eq_true h).2)
    rw [rewrite,zero,Nat.zero_add,row sym _ (sides_distinct _ nd _ _) x (sides_apart _ _ _ _ hx)] at bound
    exact bound
  let H : OddBipRectangles.System R A d :=
    ⟨fun x y h=>(sym y x).trans h,sides_apart _ _,stable,deg⟩
  have order' : (pool A).length+3≤4*d := by rw [sides_length];exact order
  have budget (i) (p : Nat) (l : 3≤p) (h : p≤2*m-3) : 
      (missing R A i).card<OddWidePaths.rectangle d p := by
    have good:=dense p l h
    have cap' : G.edgeCountIn xs+(missing R A i).card≤xs.length*xs.length/4 :=
      defect sym nd part stable i
    unfold G at cap'
    omega
  have stock:=D.lo
  let seed : Seed colour blue 4 := ⟨A,List.nodup_append.mpr
    ⟨sides_distinct _ nd _ _,sides_distinct _ nd _ _,sides_apart _ _ _⟩,
    stable,OddWidePaths.exact_paths H (by omega) order' (fun i=>by have := cap i;omega) budget⟩
  have strong : Strong seed := by
    intro i x hx
    refine ⟨_,lo.trans (deg i x hx),?_⟩
    intro y hy
    exact neighbour_info hy
  exact OddWideSeed.excludes seed D strong (size.trans_eq (sides_length _ _).symm)

#print axioms excluded
end Erdos556External.OddWideBip
