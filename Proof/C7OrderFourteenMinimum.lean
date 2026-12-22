module
import all C7DenseBipartiteFivePaths
import all C7OrderThirteenExtremal

/-! The first deletion step toward the order-25 extremal cap. A
non-bipartite graph of order fourteen and at least 42 edges, with no
seven-cycle, has minimum degree at least six. -/
namespace Erdos556External.C7OrderFourteenMinimum

open RamseyC9 ExteriorBlockReduction
open C7DenseBipartiteFivePaths (defects defect)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

noncomputable def degree {n : Nat} (G : Graph n) := G.degreeIn (List.finRange n)

private theorem degree_set {n : Nat} (G : Graph n) (S : Finset (Fin n)) (x : Fin n) :
    G.degreeIn S.toList x=(S.filter (fun y=>G.Adj x y)).card := by
  unfold Graph.degreeIn
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (List.filter_sublist.nodup S.nodup_toList)]
  congr
  ext y
  simp

private theorem absent_edges {n : Nat} (G : Graph n) (xs : List (Fin n))
    (independent : ∀ x∈xs,∀ y∈xs,¬G.Adj x y) : G.edgeCountIn xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have zero : G.degreeIn xs x=0 := List.countP_eq_zero.mpr
      (fun y hy test=>independent _ (by simp) _ (List.mem_cons_of_mem x hy) (of_decide_eq_true test))
    have remaining := ih (fun x' hx' y hy=>independent _ (List.mem_cons_of_mem x hx')
      _ (List.mem_cons_of_mem x hy))
    change G.degreeIn xs x+G.edgeCountIn xs=0
    omega

private theorem directed_count {n : Nat} (G : Graph n) (A B : Finset (Fin n)) :
    ((A ×ˢ B).filter (fun p=>G.Adj p.1 p.2)).card=∑ x∈A,G.degreeIn B.toList x := by
  rw [Finset.card_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [degree_set,Finset.card_filter]

private theorem budget_identity {n : Nat} (G : Graph n) (A B : Finset (Fin n))
    (apart : Disjoint A B) (cover : A∪B=Finset.univ)
    (noA : ∀ x∈A,∀ y∈A,¬G.Adj x y) (noB : ∀ x∈B,∀ y∈B,¬G.Adj x y) :
    (defects G A B).card+G.edgeCount = A.card*B.card := by
  have flatten : (A.toList++B.toList).Perm (List.finRange n) := by
    have separate : ∀ x∈A.toList,∀ y∈B.toList,x≠y := by
      intro x hx y hy hit
      exact Finset.disjoint_left.mp apart (Finset.mem_toList.mp hx) (hit.symm ▸ Finset.mem_toList.mp hy)
    apply (List.perm_ext_iff_of_nodup
      (List.nodup_append.mpr ⟨A.nodup_toList,B.nodup_toList,separate⟩) (List.nodup_finRange n)).mpr
    intro x
    simp only [List.mem_append,Finset.mem_toList,List.mem_finRange,iff_true]
    exact Finset.mem_union.mp (cover ▸ Finset.mem_univ x)
  have sum := G.edgeCountIn_perm flatten
  rw [Graph.edgeCountIn_finRange,Graph.edgeCountIn_append,
    absent_edges G A.toList (fun _ hx _ hy=>noA _ (Finset.mem_toList.mp hx) _ (Finset.mem_toList.mp hy)),
    absent_edges G B.toList (fun _ hx _ hy=>noB _ (Finset.mem_toList.mp hx) _ (Finset.mem_toList.mp hy)),
    Nat.zero_add] at sum
  have repr : (∑ x∈A,G.degreeIn B.toList x)=(A.toList.map (G.degreeIn B.toList)).sum := by
    simp [←List.sum_toFinset (G.degreeIn B.toList) A.nodup_toList]
  have total := Finset.card_filter_add_card_filter_not
    (s:=A ×ˢ B) (fun p=>G.Adj p.1 p.2)
  rw [directed_count,repr,sum,Finset.card_product] at total
  have reversed := total
  rw [Nat.add_comm] at reversed
  exact reversed

private theorem row_defects {n : Nat} (G : Graph n) (A B : Finset (Fin n)) (side : Bool)
    (part : Fin n→Bool) (proper : ∀ u v,G.Adj u v→part u≠part v)
    (sideA : ∀ x,x∈A↔part x=side) (sideB : ∀ x,x∈B↔part x≠side) :
    (∀ x∈A,B.card≤degree G x+(defects G A B).card) ∧
      (∀ x∈B,A.card≤degree G x+(defects G A B).card) := by
  classical
  have degreeFull (x : Fin n) :
      degree G x=((Finset.univ : Finset (Fin n)).filter (fun y=>G.Adj x y)).card := by
    have reorder : (Finset.univ : Finset (Fin n)).toList.Perm (List.finRange n) := by
      apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange n)).mpr
      simp
    rw [←degree_set,degree]
    exact (reorder.countP_eq _).symm
  constructor
  · intro x hx
    have same : (B.filter (fun y=>G.Adj x y))=Finset.univ.filter (fun y=>G.Adj x y) := by
      ext y
      constructor
      · intro h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
      intro h
      have edge := (Finset.mem_filter.mp h).2
      have hy : y∈B := (sideB y).mpr (fun eq=>proper _ _ edge (((sideA x).mp hx).trans eq.symm))
      exact Finset.mem_filter.mpr ⟨hy,edge⟩
    have rows := Finset.card_filter_add_card_filter_not (s:=B) (fun y=>G.Adj x y)
    have pay : (B.filter (fun y=>¬G.Adj x y)).card≤(defects G A B).card := by
      let embed : Fin n ↪ Fin n × Fin n := ⟨fun y=>(x,y),fun _ _ h=>congrArg Prod.snd h⟩
      have inclusion : (B.filter (fun y=>¬G.Adj x y)).map embed⊆defects G A B := by
        intro e mem
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp mem
        exact (defect G A B x y).mpr ⟨hx,(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2⟩
      simpa using Finset.card_le_card inclusion
    rw [same,←degreeFull] at rows
    omega
  intro x hx
  have same : (A.filter (fun y=>G.Adj x y))=Finset.univ.filter (fun y=>G.Adj x y) := by
    ext y
    constructor
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
    intro h
    have edge := (Finset.mem_filter.mp h).2
    have different : part x≠part y := proper _ _ edge
    have hy : y∈A := (sideA y).mpr (by cases hX : part x <;> cases hY : part y <;> cases side <;>
      simp_all)
    exact Finset.mem_filter.mpr ⟨hy,edge⟩
  have rows := Finset.card_filter_add_card_filter_not (s:=A) (fun y=>G.Adj x y)
  have pay : (A.filter (fun y=>¬G.Adj x y)).card≤(defects G A B).card := by
    let embed : Fin n ↪ Fin n × Fin n := ⟨fun y=>(y,x),fun _ _ h=>congrArg Prod.fst h⟩
    have inclusion : (A.filter (fun y=>¬G.Adj x y)).map embed⊆defects G A B := by
      intro e mem
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp mem
      exact (defect G A B y x).mpr ⟨(Finset.mem_filter.mp hy).1,hx,
        fun e=>(Finset.mem_filter.mp hy).2 (G.symmetric e)⟩
    simpa using Finset.card_le_card inclusion
  rw [same,←degreeFull] at rows
  omega

private def removal (v : Fin 14) := (Finset.univ : Finset (Fin 14)).erase v

private theorem removalSize (v : Fin 14) : (removal v).card=13 := by
  simp [removal,Finset.card_erase_of_mem]

private noncomputable def retained (v : Fin 14) : Fin 13 ↪ Fin 14 :=
  (Finset.equivFinOfCardEq (removalSize v)).symm.toEmbedding.trans
    ⟨Subtype.val,Subtype.val_injective⟩

private theorem range_retained (v w : Fin 14) : w∈Set.range (retained v) ↔ w≠v := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (Finset.mem_erase.mp ((Finset.equivFinOfCardEq (removalSize v)).symm i).property).1
  intro ne
  let W : removal v := ⟨w,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩⟩
  exact ⟨(Finset.equivFinOfCardEq (removalSize v)) W,
    congrArg Subtype.val ((Finset.equivFinOfCardEq (removalSize v)).symm_apply_apply W)⟩

private theorem delete_degree (G : Graph 14) (v : Fin 14) :
    G.edgeCount=(G.induced (retained v)).edgeCount+degree G v ∧
      ∀ w : Fin 13,degree G (retained v w) ≤ degree (G.induced (retained v)) w+1 := by
  classical
  let F := retained v
  let L := (List.finRange 13).map F
  have once := (List.nodup_finRange 13).map F.injective
  have mem (w : Fin 14) : w∈L ↔ w≠v := by
    exact (show w∈L ↔ w∈Set.range F from by simp [L,Set.mem_range]).trans (range_retained v w)
  have complete : (v::L).Perm (List.finRange 14) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨fun h=>(mem v).mp h rfl,once⟩)
      (List.nodup_finRange 14)).mpr
    intro w
    by_cases eq : w=v <;> simp [mem,eq]
  have measure := G.edgeCountIn_perm complete
  rw [G.edgeCountIn_finRange] at measure
  change G.degreeIn L v+G.edgeCountIn L=G.edgeCount at measure
  have remainder := G.edgeCountIn_induced F (List.finRange 13)
  rw [Graph.edgeCountIn_finRange] at remainder
  change (G.induced (retained v)).edgeCount=G.edgeCountIn L at remainder
  have degreeSplit (u : Fin 14) : degree G u=
      (if G.Adj u v then 1 else 0)+G.degreeIn L u := by
    have sum := complete.countP_eq (p:=fun y=>decide (G.Adj u y))
    simp only [List.countP_cons,decide_eq_true_eq] at sum
    change degree G u=(if G.Adj u v then 1 else 0)+G.degreeIn L u
    unfold degree Graph.degreeIn
    omega
  refine ⟨?_,?_⟩
  · rw [degreeSplit,ite_eq_right (G.loopless v),Nat.zero_add,remainder]
    omega
  intro w
  change degree G (F w)≤degree (G.induced F) w+1
  have same : degree (G.induced F) w=G.degreeIn L (F w) := by
    unfold degree Graph.degreeIn L
    rw [List.countP_map]
    apply List.countP_congr
    intro x _
    rfl
  rw [degreeSplit,←same]
  split <;> omega

private theorem both_sides (G : Graph 14) (v : Fin 14) (odd : ¬G.Bipartite)
    (part : Fin 13→Bool) (proper : ∀ a b,(G.induced (retained v)).Adj a b→part a≠part b)
    (side : Bool) : ∃ a,part a=side ∧ G.Adj v (retained v a) := by
  classical
  by_contra! misses
  let label (x : Fin 14) := if h : x≠v then part (Classical.choose ((range_retained v x).mpr h)) else side
  have onV : label v=side := by simp [label]
  have onRest (a : Fin 13) : label (retained v a)=part a := by
    have off := (range_retained v (retained v a)).mp ⟨a,rfl⟩
    unfold label
    rw [dite_eq_left off,(retained v).injective (Classical.choose_spec ((range_retained v _).mpr off))]
  apply odd
  refine ⟨label,?_⟩
  intro a b edge
  by_cases va : a=v
  · subst a
    have no : b≠v := fun h=>G.loopless _ (h ▸ edge)
    obtain ⟨x,rfl⟩ := (range_retained v b).mpr no
    rw [onV,onRest]
    exact fun eq=>misses x eq.symm edge
  obtain ⟨x,rfl⟩ := (range_retained v a).mpr va
  by_cases vb : b=v
  · subst b
    rw [onV,onRest]
    exact fun eq=>misses x eq (G.symmetric edge)
  obtain ⟨y,rfl⟩ := (range_retained v b).mpr vb
  rw [onRest,onRest]
  exact proper x y edge

theorem minimum (G : Graph 14) (odd : ¬G.Bipartite) (dense : 42≤G.edgeCount)
    (absent : ¬ContainsExact G 7) : ∀ a,6≤degree G a := by
  classical
  obtain ⟨v,_,lowest⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 14)) (degree G)
    ⟨0,Finset.mem_univ _⟩
  by_cases enough : 6≤degree G v
  · exact fun a=>enough.trans (lowest a (Finset.mem_univ _))
  exfalso
  let F := retained v
  let H := G.induced F
  have ⟨tally,lower⟩ := delete_degree G v
  change G.edgeCount=H.edgeCount+degree G v at tally
  have rest : 37≤H.edgeCount := by omega
  have noCycle : ¬ContainsExact H 7 := fun h=>absent (exact_cycle_of_induced G F F.injective h)
  have bip : H.Bipartite := by
    by_contra no
    have cap := C7OrderThirteenExtremal.nonbipartite_cap H no noCycle
    omega
  obtain ⟨part,proper⟩ := bip
  let size (c : Bool) := ((Finset.univ : Finset (Fin 13)).filter (fun i=>part i=c)).card
  let side := if size true≤size false then true else false
  let A := (Finset.univ : Finset (Fin 13)).filter (fun i=>part i=side)
  let B := (Finset.univ : Finset (Fin 13)).filter (fun i=>part i≠side)
  have sideA (x : Fin 13) : x∈A ↔ part x=side := by simp [A]
  have sideB (x : Fin 13) : x∈B ↔ part x≠side := by simp [B]
  have order : A.card≤B.card := by
    have equal (s : Bool) : (Finset.univ.filter (fun i=>part i≠s)).card=size (!s) := by
      unfold size
      congr 1
      ext i
      cases hi : part i <;> cases s <;> simp [hi]
    change size side≤(Finset.univ.filter (fun i=>part i≠side)).card
    rw [equal]
    unfold side
    split
    next h => exact h
    next h => exact Nat.le_of_lt (Nat.lt_of_not_ge h)
  have parts : A.card+B.card=13 := by
    simpa [A,B] using Finset.card_filter_add_card_filter_not
      (s:=(Finset.univ : Finset (Fin 13))) (fun i=>part i=side)
  have apart : Disjoint A B := Finset.disjoint_left.mpr
    (fun {i} hi hj=>(sideB i).mp hj ((sideA i).mp hi))
  have cover : A∪B=Finset.univ := by
    ext i
    simp only [Finset.mem_union,Finset.mem_univ,iff_true,sideA,sideB]
    exact em _
  have noA (x : Fin 13) (hx : x∈A) (y : Fin 13) (hy : y∈A) : ¬H.Adj x y :=
    fun edge=>proper _ _ edge (((sideA x).mp hx).trans ((sideA y).mp hy).symm)
  have noB (x : Fin 13) (hx : x∈B) (y : Fin 13) (hy : y∈B) : ¬H.Adj x y := by
    intro edge
    have diff := proper _ _ edge
    have hX := (sideB x).mp hx
    have hY := (sideB y).mp hy
    cases X : part x <;> cases Y : part y <;> cases side <;> simp_all
  have counts := budget_identity H A B apart cover noA noB
  have sizes : 5≤A.card ∧ 7≤B.card ∧ A.card*B.card≤42 := by
    let a : Fin 14 := ⟨A.card,by omega⟩
    let b : Fin 14 := ⟨B.card,by omega⟩
    have arithmetic : ∀ a b : Fin 14,a.val≤b.val → a.val+b.val=13 → 37≤a.val*b.val →
      5≤a.val ∧ 7≤b.val ∧ a.val*b.val≤42 := by decide +kernel
    have income : 37≤A.card*B.card := by omega
    exact arithmetic a b order parts income
  have room : (defects H A B).card≤5 := by have := sizes.2.2;omega
  have tall (u : Fin 13) : 2≤degree H u := by
    by_contra! small
    have low := lowest (F u) (Finset.mem_univ _)
    have comp := lower u
    change degree G (F u)≤degree H u+1 at comp
    have stock : 40≤H.edgeCount := by omega
    have ⟨aPay,bPay⟩ := row_defects H A B side part proper sideA sideB
    have budget : (defects H A B).card≤2 := by have := sizes.2.2;omega
    have which : u∈A ∨ u∈B := Finset.mem_union.mp (cover ▸ Finset.mem_univ u)
    rcases which with ha|hb
    · have big := aPay u ha
      have := sizes.2.1
      omega
    have big := bPay u hb
    have := sizes.1
    omega
  obtain ⟨a,ha,va⟩ := both_sides G v odd part proper side
  obtain ⟨b,hb,vb⟩ := both_sides G v odd part proper (!side)
  have aA := (sideA a).mpr ha
  have opposite : ∀ s : Bool,(!s)≠s := by decide +kernel
  have bB : b∈B := (sideB b).mpr (hb.symm ▸ opposite side)
  have neighbours : (A.filter (fun u=>H.Adj b u)).card=degree H b := by
    have setEq : A.filter (fun u=>H.Adj b u)=(Finset.univ : Finset (Fin 13)).filter (fun u=>H.Adj b u) := by
      ext u
      constructor
      · intro h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
      intro h
      have edge := (Finset.mem_filter.mp h).2
      have diff := proper b u edge
      have other : ∀ s p : Bool,(!s)≠p → p=s := by decide +kernel
      have uA : part u=side := other side (part u) (hb ▸ diff)
      exact Finset.mem_filter.mpr ⟨(sideA u).mpr uA,edge⟩
    rw [setEq,←degree_set]
    have all : (Finset.univ : Finset (Fin 13)).toList.Perm (List.finRange 13) := by
      apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr
      simp
    exact all.countP_eq _
  obtain ⟨c,hc,ca⟩ := Finset.exists_mem_ne (a:=a) (s:=A.filter (fun u=>H.Adj b u))
    (by rw [neighbours];exact tall b)
  have last : ∃ c∈A,c≠a ∧ H.Adj c b :=
    ⟨c,(Finset.mem_filter.mp hc).1,ca,H.symmetric (Finset.mem_filter.mp hc).2⟩
  obtain ⟨P⟩ := C7DenseBipartiteFivePaths.prescribed H A B apart sizes.1 sizes.2.1 room aA bB last
  let Q : G.SimplePath 5 (F a) (F b) :=
    ⟨F∘P.path.vertex,F.injective.comp P.path.injective,congrArg F P.path.first,
      congrArg F P.path.last,P.path.consecutive⟩
  have avoidV (i : Fin 6) : Q.vertex i≠v :=
    (range_retained _ _).mp ⟨P.path.vertex i,rfl⟩
  let R := Q.snoc v avoidV (G.symmetric vb)
  exact absent ⟨R.vertex,R.injective,G.cycle_embedding_of_closed_path R va⟩

#print axioms minimum
end Erdos556External.C7OrderFourteenMinimum
