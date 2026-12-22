module
import all C5NeighbourhoodReserve

/-! Christian Hissibini, private. In the actual neighbourhood of a
vertex of a pentagon-free graph, a component with a centre of degree at
least two is a star or a triangle. This bounds the induced edge count. -/
namespace Erdos556External.C5NeighbourhoodEdges

open RamseyC12 C12RimSplice C12ShortCircumference C12RostaRed
open C5NeighbourhoodDissociation C5ArrangeMatching C5NeighbourhoodReserve
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

theorem degree_card {n : Nat} (G : Graph n) (S : Finset (Fin n)) (x : Fin n) :
    G.degreeIn S.toList x=(S.filter (fun y=>G.adj x y=true)).card := by
  classical
  have h := S.nodup_toList.card_eq_countP (P:=fun y=>G.adj x y=true)
  have agree : (fun y=>decide (G.adj x y=true))=G.adj x := by
    funext y
    cases G.adj x y <;> rfl
  rw [agree] at h
  simpa [Graph.degreeIn] using h.symm

theorem edge_split {n : Nat} (G : Graph n) (A B : Finset (Fin n)) (disjoint : Disjoint A B) :
    G.edgeCountIn (A∪B).toList=
      G.edgeCountIn A.toList+G.edgeCountIn B.toList+G.cutCount A.toList B.toList := by
  classical
  have separate (a : Fin n) (ha : a∈A.toList) (b : Fin n) (hb : b∈B.toList) : a≠b := by
    rintro rfl
    exact Finset.disjoint_left.mp disjoint (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)
  have sets : ((A∪B).toList).Perm (A.toList++B.toList) := by
    apply (List.perm_ext_iff_of_nodup (A∪B).nodup_toList
      (List.nodup_append.mpr ⟨A.nodup_toList,B.nodup_toList,separate⟩)).mpr
    intro x
    simp
  exact (G.edgeCountIn_perm sets).trans (G.edgeCountIn_append _ _)

theorem no_edges {n : Nat} (G : Graph n) (L : List (Fin n))
    (indep : ∀ x∈L,∀ y∈L,G.adj x y=false) : G.edgeCountIn L=0 := by
  induction L with
  | nil => rfl
  | cons x rest ih =>
    have across := G.cutCount_zero [x] rest (fun z hz y hy=>by
      have same : z=x := List.mem_singleton.mp hz
      rw [same]
      exact indep x List.mem_cons_self y (List.mem_cons_of_mem _ hy))
    have later := ih (fun y hy z hz=>indep y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz))
    change G.edgeCountIn ([x]++rest)=0
    rw [G.edgeCountIn_append,across,later]
    simp [Graph.edgeCountIn,Graph.degreeIn]

theorem at_most_vertices_and_equality {n : Nat} (G : Graph n) (S : Finset (Fin n))
    (p4 : NoThree (relation G) S) :
    G.edgeCountIn S.toList≤S.card ∧ (G.edgeCountIn S.toList=S.card → S.card%3=0) := by
  classical
  let H := relation G
  have apart {a b : Fin n} (edge : H.Adj a b) : a≠b := fun eq=>H.loopless b (eq ▸ edge)
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases sparse : UniqueNeighbour H S
    · have each (x : Fin n) (hx : x∈S.toList) : G.degreeIn S.toList x≤1 := by
        rw [degree_card]
        exact Finset.card_le_one.mpr (fun a ha b hb=>
          sparse x (Finset.mem_toList.mp hx) a (Finset.mem_filter.mp ha).1
            b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
      have total := sum_map_le S.toList (G.degreeIn S.toList) (fun _=>1)
        (fun x hx=>each x hx)
      have handshake := G.degree_sum S.toList
      simp at total handshake
      exact ⟨by omega,fun equal=>by omega⟩
    simp only [UniqueNeighbour,not_forall,not_imp] at sparse
    obtain ⟨v,hv,x,hx,y,hy,vx,vy,xy⟩ := sparse
    let A := S.filter (fun z=>G.adj v z=true)
    let T := insert v A
    let B := S \ T
    have within : A⊆S := Finset.filter_subset _ _
    have outside : B⊆S := Finset.sdiff_subset
    have xA : x∈A := Finset.mem_filter.mpr ⟨hx,vx⟩
    have yA : y∈A := Finset.mem_filter.mpr ⟨hy,vy⟩
    have noV : v∉A := fun h=>H.loopless v (Finset.mem_filter.mp h).2
    have tIn : T⊆S := Finset.insert_subset_iff.mpr ⟨hv,within⟩
    have vIn : v∈T := Finset.mem_insert_self _ _
    have noCross (a : Fin n) (ha : a∈T) (b : Fin n) (hb : b∈B) : G.adj a b=false := by
      apply Bool.eq_false_of_not_eq_true
      intro link
      have off := (Finset.mem_sdiff.mp hb).2
      rcases Finset.mem_insert.mp ha with rfl | aA
      · exact off (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨outside hb,link⟩))
      have bv : b≠v := fun eq=>off (eq.symm ▸ vIn)
      have fresh (z : Fin n) (hz : z∈A) : b≠z :=
        fun eq=>off (Finset.mem_insert_of_mem (eq.symm ▸ hz))
      have av := H.symmetric (Finset.mem_filter.mp aA).2
      by_cases sa : a=x
      · have ay : a≠y := fun eq=>xy (sa.symm.trans eq)
        exact p4 b (outside hb) a (within aA) v hv y hy bv (fresh y yA) ay (H.symmetric link) av vy
      exact p4 b (outside hb) a (within aA) v hv x hx bv (fresh x xA) sa (H.symmetric link) av vx
    have atLeastTwo : 2≤A.card := Finset.one_lt_card.mpr ⟨x,xA,y,yA,xy⟩
    have inside : G.edgeCountIn A.toList≤1 ∧ (G.edgeCountIn A.toList=1 → A.card=2) := by
      by_cases small : A.card≤2
      · have pay := G.edgeCountIn_le_pairBudget A.toList
        rw [Finset.length_toList] at pay
        have exactCard : A.card=2 := by omega
        rw [exactCard] at pay
        exact ⟨pay.trans (by decide),fun _=>exactCard⟩
      suffices clean : ∀ a∈A,∀ b∈A,G.adj a b=false by
        rw [no_edges G A.toList (fun a ha b hb=>clean a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb))]
        exact ⟨by decide,by simp⟩
      intro a ha b hb
      apply Bool.eq_false_of_not_eq_true
      intro edge
      have leftLoss : A.card≤(A.erase a).card+1 := by rw [Finset.card_erase_of_mem ha];omega
      have enough : 1<(A.erase a).card := by omega
      obtain ⟨c,hc,cb⟩ := Finset.exists_mem_ne enough b
      obtain ⟨ca,cA⟩ := Finset.mem_erase.mp hc
      have va : H.Adj v a := (Finset.mem_filter.mp ha).2
      have vc : H.Adj v c := (Finset.mem_filter.mp cA).2
      have vb : H.Adj v b := (Finset.mem_filter.mp hb).2
      exact p4 c (within cA) v hv a (within ha) b (within hb) ca cb (apart vb)
        (H.symmetric vc) va edge
    let C : Finset (Fin n) := {v}
    have disjoint : Disjoint C A := Finset.disjoint_left.mpr (by simpa [C] using noV)
    have tJoin : T=C∪A := by simp [T,C]
    have star : G.cutCount C.toList A.toList=A.card := by
      have singleton : C.toList=[v] := by simp [C]
      rw [singleton]
      change G.degreeIn A.toList v+0=A.card
      rw [Nat.add_zero,degree_card]
      have allNear : A.filter (fun z=>G.adj v z=true)=A := by
        ext z
        constructor
        · exact fun h=>(Finset.mem_filter.mp h).1
        · exact fun h=>Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp h).2⟩
      exact congrArg Finset.card allNear
    have singleton : G.edgeCountIn C.toList=0 := by simp [C,Graph.edgeCountIn,Graph.degreeIn]
    have tEdges : G.edgeCountIn T.toList≤T.card ∧ (G.edgeCountIn T.toList=T.card→T.card=3) := by
      have budget := edge_split G C A disjoint
      rw [singleton,star,←tJoin] at budget
      have tSize : T.card=A.card+1 := Finset.card_insert_of_notMem noV
      refine ⟨by have half:=inside.1;omega,?_⟩
      intro eq
      have width := inside.2 (by omega)
      omega
    have minor : B⊂S := Finset.ssubset_iff_subset_ne.mpr ⟨outside,fun eq=>
      (Finset.mem_sdiff.mp (eq.symm ▸ hv)).2 vIn⟩
    have bEdges := ih B minor (fun a ha b hb c hc d hd=>
      p4 a (outside ha) b (outside hb) c (outside hc) d (outside hd))
    have cover : T∪B=S := by
      ext z
      by_cases h : z∈T
      · simp [B,h,tIn h]
      simp [B,h]
    have split : Disjoint T B := Finset.disjoint_left.mpr (fun _ h near=>(Finset.mem_sdiff.mp near).2 h)
    have tZero := G.cutCount_zero T.toList B.toList (fun a ha b hb=>
      noCross a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb))
    have final := edge_split G T B split
    rw [cover,tZero] at final
    have counts := Finset.card_union_of_disjoint split
    rw [cover] at counts
    obtain ⟨tBound,tExact⟩ := tEdges
    obtain ⟨bBound,bExact⟩ := bEdges
    refine ⟨by omega,?_⟩
    intro equal
    have ts := tExact (by omega)
    have bs := bExact (by omega)
    omega

theorem at_most_vertices {n : Nat} (G : Graph n) (S : Finset (Fin n))
    (p4 : NoThree (relation G) S) : G.edgeCountIn S.toList≤S.card :=
  (at_most_vertices_and_equality G S p4).1

set_option pp.fullNames true in
#check @at_most_vertices
#print axioms at_most_vertices_and_equality
#print axioms at_most_vertices

end Erdos556External.C5NeighbourhoodEdges
