module
import all C13AfterThirty
import all OddRectangleBook
import all Erdos556External.ActualInitialPaths
import all Erdos556External.AdaptiveCutCaps
import all Erdos556External.ActualSeparatorBudget
import all Erdos556External.InitialCoreConnectivity

namespace Erdos556External.C13BipCore
open Erdos556 RamseyC9 C13DoubleLayer C13StrongSeed OddBipRectangles BipartiteLayerTransport
open ActualInitialPaths (sides mem_sides sides_distinct sides_length sides_cover sides_apart)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {colour : Erdos556.EdgeColouring 49} {sym : ∀ x y,colour x y=colour y x} {blue : Fin 3}
  {xs : List (Fin 49)} {part : {v : Fin 49 // v∈xs}→Bool}

theorem ordered (nd : xs.Nodup) (part : {v : Fin 49 // v∈xs}→Bool)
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

theorem row (sym : ∀ x y,colour x y=colour y x) (L : List (Fin 49)) (nd : L.Nodup)
    (x : Fin 49) (off : ∀ y∈L,x≠y) :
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
    (part : {v : Fin 49 // v∈xs}→Bool)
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
    (part : {v : Fin 49 // v∈xs}→Bool)
    (proper : ∀ x y : {v : Fin 49 // v∈xs}, (colourGraph colour sym blue).Adj x.val y.val→part x≠part y)
    (d : Nat) (lo : 10≤d) (hi : d≤11) (size : 24≤xs.length)
    (order : xs.length+3≤4*d) (minimum : ∀ x∈xs,d≤(colourGraph colour sym blue).degreeIn xs x)
    (dense : xs.length*xs.length/4<(colourGraph colour sym blue).edgeCountIn xs+
      (if d=10 then 98 else 128)) : False := by
  classical
  let G:=colourGraph colour sym blue
  let A:=sides xs part
  let R:=fun x y=>colour x y=blue
  have stable (i) (x) (hx : x∈A i) (y) (hy : y∈A i) (diff : x≠y) : ¬R x y := by
    obtain ⟨xold,xi⟩:= (mem_sides _ _ _ _).mp hx
    obtain ⟨yold,yi⟩:= (mem_sides _ _ _ _).mp hy
    exact fun e=>proper ⟨x,xold⟩ ⟨y,yold⟩ ⟨diff,e⟩ (xi.trans yi.symm)
  have cap (i) : (A i).length≤20 := D.stable _ (sides_distinct _ nd _ i) (stable i)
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
  have budget (i) : (missing R A i).card<(if d=10 then 98 else 128) := by
    have cap' : G.edgeCountIn xs+(missing R A i).card≤xs.length*xs.length/4 :=
      defect sym nd part stable i
    unfold G at cap'
    omega
  let seed : Seed colour blue 4 := ⟨A,List.nodup_append.mpr
    ⟨sides_distinct _ nd _ _,sides_distinct _ nd _ _,sides_apart _ _ _⟩,
    stable,OddBipSeeds.exact_paths H lo hi order' cap budget⟩
  have strong : Strong seed := by
    intro i x hx
    refine ⟨_,lo.trans (deg i x hx),?_⟩
    intro y hy
    exact neighbour_info hy
  exact C13StrongSeed.excludes seed D strong (size.trans_eq (sides_length _ _).symm)

#print axioms excluded
end Erdos556External.C13BipCore

/-! The least-order dense subgraph of the actual r153 colour. -/
namespace Erdos556External.C13DenseCore
open Erdos556 RamseyC9 SimpleGraph C13DoubleLayer ActualSeparatorBudget
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def floor (s : Nat) := if s≤37 then 10 else if s≤42 then 11 else if s≤46 then 12 else 13

def links (s : Nat) :=
  if 49≤s then 10 else if 45≤s then 9 else if 43≤s then 8 else 7

def cap (s : Nat) :=
  if s≤24 then AdaptiveCutCaps.cap 6 0 s
  else if s≤37 then 144+9*(s-24)
  else if s≤42 then 261+10*(s-37)
  else if s≤46 then 311+11*(s-42)
  else 355+12*(s-46)

private theorem recurrence {s : Nat} (young : 25≤s) (upper : s≤49) :
    cap s=cap (s-1)+(floor s-1) := by
  have rows : ∀ j : Fin 50,25≤j.val → cap j.val=cap (j.val-1)+(floor j.val-1) := by
    decide +kernel
  exact rows ⟨s,by omega⟩ young

structure Core (G : Graph 49) where
  vertices : List (Fin 49)
  once : vertices.Nodup
  lower : 25≤vertices.length
  upper : vertices.length≤49
  proper : ∀ xs : List (Fin 49),xs.Nodup → xs.length<vertices.length →
    G.edgeCountIn xs≤cap xs.length
  dense : cap vertices.length<G.edgeCountIn vertices
  minimum : ∀ v∈vertices,floor vertices.length≤G.degreeIn vertices v

variable {colour : Erdos556.EdgeColouring 49} {sym : ∀ x y,colour x y=colour y x} {blue : Fin 3}
  {G : Graph 49}

theorem recruit (colour : Erdos556.EdgeColouring 49) (sym : ∀ x y,colour x y=colour y x)
    (absent : ¬MonochromaticCycle 13 colour) :
    ∃ blue,Nonempty (Data colour sym blue) ∧ Nonempty (Core (colourGraph colour sym blue)) := by
  classical
  obtain ⟨c,D,_,⟨X,once,atTop,above⟩,_⟩ := C13AfterThirty.frontier colour sym absent
  let H:=colourGraph colour sym c
  let P (s : Nat) := ∃ L : List (Fin 49),L.Nodup ∧ L.length=s ∧ cap s<H.edgeCountIn L
  have terminal : cap X.length<C13OddRimBudget.manuscriptFloor X.length := by
    rcases atTop with first|last
    · rw [first];decide +kernel
    rw [last];decide +kernel
  have good : ∃ s,P s := ⟨X.length,X,once,rfl,terminal.trans_le above⟩
  obtain ⟨L,distinct,len,dense⟩:=Nat.find_spec good
  rw [←len] at dense
  have proper (xs : List (Fin 49)) (nd : xs.Nodup) (less : xs.length<L.length) :
      H.edgeCountIn xs≤cap xs.length := by
    by_contra! excess
    exact Nat.find_min good (show xs.length<Nat.find good by omega) ⟨xs,nd,rfl,excess⟩
  have low : 25≤L.length := by
    by_contra! small
    rw [cap,ite_eq_left (show L.length≤24 by omega)] at dense
    exact Nat.not_lt_of_ge (AdaptiveCutCaps.actual_small_cap (m:=6) (C:=0) (by decide)
      colour sym c absent L distinct (by omega)) dense
  have high : L.length≤49 := by
    have := distinct.length_le_of_subset
      (show L⊆List.finRange 49 from fun _ _=>List.mem_finRange _)
    simpa using this
  have stock (x) (mem : x∈L) : floor L.length≤H.degreeIn L x := by
    have sz : (L.erase x).length=L.length-1 := List.length_erase_of_mem mem
    have bound:=proper (L.erase x) (distinct.erase x) (by omega)
    rw [sz] at bound
    have split:=H.edgeCountIn_erase mem
    have add:=recurrence low high
    omega
  exact ⟨c,⟨D⟩,⟨⟨L,distinct,low,high,proper,dense,stock⟩⟩⟩

theorem nonbip (D : Data colour sym blue) (K : Core (colourGraph colour sym blue))
    (part : {v : Fin 49 // v∈K.vertices}→Bool)
    (proper : ∀ x y : {v : Fin 49 // v∈K.vertices},
      (colourGraph colour sym blue).Adj x.val y.val → part x≠part y) : False := by
  let s:=K.vertices.length
  have low : 25≤s:=K.lower
  have high : s≤49:=K.upper
  have small : s≤40 := by
    let A := ActualInitialPaths.sides K.vertices part
    have side (i : Bool) : (A i).length≤20 := by
      apply D.stable _ (ActualInitialPaths.sides_distinct _ K.once _ _)
      intro x hx y hy diff edge
      obtain ⟨a,left⟩:=(ActualInitialPaths.mem_sides _ _ _ _).mp hx
      obtain ⟨b,right⟩:=(ActualInitialPaths.mem_sides _ _ _ _).mp hy
      exact proper ⟨x,a⟩ ⟨y,b⟩ ⟨diff,edge⟩ (left.trans right.symm)
    have sizes : (A false).length+(A true).length=s := by
      rw [←List.length_append]
      exact ActualInitialPaths.sides_length _ _
    have left:=side false
    have right:=side true
    omega
  have bound : 10≤floor s ∧ floor s≤11 ∧ s+3≤4*floor s ∧
      s*s/4<cap s+1+(if floor s=10 then 98 else 128) := by
    have rows : ∀ j : Fin 41,25≤j.val → 10≤floor j.val ∧ floor j.val≤11 ∧
        j.val+3≤4*floor j.val ∧ j.val*j.val/4<cap j.val+1+(if floor j.val=10 then 98 else 128) :=
      by decide +kernel
    exact rows ⟨s,by omega⟩ low
  have density : cap s+1≤(colourGraph colour sym blue).edgeCountIn K.vertices := K.dense
  exact C13BipCore.excluded D K.once part proper (floor s) bound.1 bound.2.1 (by have := K.lower;omega)
    bound.2.2.1 K.minimum (bound.2.2.2.trans_le (Nat.add_le_add_right density _))

def cost (s t a : Nat) :=
  let b:=s-t-a
  min (cap (a+t)+cap (t+b)) (min (cap a+a*t+cap (t+b)) (cap b+b*t+cap (a+t)))

private theorem cuts : ∀ r : Fin 25,∀ k : Fin 10,∀ h : Fin 50,
    let s:=r.val+25
    let t:=k.val
    let a:=h.val
    t<links s → a+t<s → floor s+1≤a+t → floor s+1≤s-a → cost s t a≤cap s :=
  by decide +kernel

private theorem raw (G : Graph 49) (host A S B : List (Fin 49))
    (shape : (A++S++B).Perm host) (none : ∀ x∈A,∀ y∈B,¬G.Adj x y) :
    G.edgeCountIn host≤G.edgeCountIn A+A.length*S.length+G.edgeCountIn (S++B) := by
  have eq := G.edgeCountIn_perm shape
  rw [List.append_assoc,G.edgeCountIn_append] at eq
  have rows := CutEdgeBudget.row_sum_le A (G.degreeIn (S++B)) S.length (by
    intro x hx
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G B x (none x hx),Nat.add_zero]
    exact List.countP_le_length)
  omega

theorem connectivity (K : Core G) :
    ∀ D : Set {v : Fin 49 // v∈K.vertices}, D.ncard<links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph G).induce {v|v∈K.vertices}).induce Dᶜ).Connected := by
  have low:=K.lower
  have high:=K.upper
  have width : links K.vertices.length≤10 := by unfold links;split_ifs<;>omega
  apply InitialCoreConnectivity.connectedAfterDeletion_onFamily (InitialCoreConnectivity.actualGraph G)
    K.vertices K.once (by omega)
  intro S A B few part first last cross
  have none : ∀ x∈A,∀ y∈B,¬G.Adj x y:=cross
  have swapped : (B++S++A).Perm K.vertices := by
    have s1 : (B++S++A).Perm (A++(B++S)):=List.perm_append_comm
    have s2 : (B++S).Perm (S++B):=List.perm_append_comm
    exact (show (B++S++A).Perm (A++S++B) by
      simpa only [List.append_assoc] using s1.trans (s2.append_left A)).trans part
  have reverse (y) (hy : y∈B) (x) (hx : x∈A) (e : G.Adj y x) : False :=
    none x hx y hy (G.symmetric e)
  obtain ⟨x,hx⟩:=List.exists_mem_of_ne_nil A first
  obtain ⟨y,hy⟩:=List.exists_mem_of_ne_nil B last
  have xIn := part.subset (List.mem_append_left _ (List.mem_append_left _ hx))
  have yIn := part.subset (List.mem_append_right _ hy)
  have left := side_order_of_actual_degree G _ _ _ _ part none x hx (K.minimum x xIn)
  have right := side_order_of_actual_degree G _ _ _ _ swapped reverse y hy (K.minimum y yIn)
  have size:=part.length_eq
  simp only [List.length_append] at size
  have posa:=List.length_pos_of_mem hx
  have posb:=List.length_pos_of_mem hy
  have split : B.length=K.vertices.length-S.length-A.length := by omega
  have checked : cost K.vertices.length S.length A.length≤cap K.vertices.length := by
    have e := cuts ⟨K.vertices.length-25,by omega⟩ ⟨S.length,by omega⟩ ⟨A.length,by omega⟩
    simp only [show K.vertices.length-25+25=K.vertices.length by omega] at e
    exact e few (by omega) left (by omega)
  have bound := K.proper
  have nd:=part.nodup_iff.mpr K.once
  have nleft:=(List.nodup_append.mp nd).1
  have nright:=(List.nodup_append.mp (swapped.nodup_iff.mpr K.once)).1
  have leftCap:=bound (A++S) nleft (by rw [List.length_append];omega)
  have rightCap:=bound (S++B) (List.perm_append_comm.nodup_iff.mp nright) (by rw [List.length_append];omega)
  have rightCap':=bound (B++S) nright (by rw [List.length_append];omega)
  have leftCap':=bound (S++A) (List.perm_append_comm.nodup_iff.mp nleft) (by rw [List.length_append];omega)
  have aCap:=bound A (List.nodup_append.mp nleft).1 (by omega)
  have bCap:=bound B (List.nodup_append.mp nright).1 (by omega)
  simp only [List.length_append] at leftCap rightCap leftCap' rightCap'
  rw [Nat.add_comm S.length A.length] at leftCap'
  have direct := host_edge_budget G _ _ _ _ part none
  have forward := raw G _ _ _ _ part none
  have backward := raw G _ _ _ _ swapped reverse
  have dense:=K.dense
  unfold cost at checked
  dsimp only at checked
  rw [←split] at checked
  omega

theorem frontier (colour : Erdos556.EdgeColouring 49) (sym : ∀ x y,colour x y=colour y x)
    (absent : ¬MonochromaticCycle 13 colour) :
    ∃ blue,∃ K : Core (colourGraph colour sym blue),
      (¬∃ part : {v : Fin 49 // v∈K.vertices}→Bool,∀ x y : {v : Fin 49 // v∈K.vertices},
        (colourGraph colour sym blue).Adj x.val y.val → part x≠part y) ∧
      ∀ D : Set {v : Fin 49 // v∈K.vertices}, D.ncard<links K.vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym blue)).induce
           {v|v∈K.vertices}).induce Dᶜ).Connected := by
  obtain ⟨blue,⟨D⟩,⟨K⟩⟩:=recruit colour sym absent
  exact ⟨blue,K,fun ⟨part,proper⟩=>nonbip D K part proper,connectivity K⟩

#print axioms frontier
end Erdos556External.C13DenseCore
