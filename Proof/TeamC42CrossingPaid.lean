module
import all C42ClosureNumbers
import all C46TruncatedShore
import all EvenSeparatorDeficit
import all Erdos556External.CutEdgeBudget
import all Erdos556External.Even47GraphCaps

namespace Erdos556External.TeamC42CrossingPaid
open SimpleGraph RamseyC9 Finset Erdos556External.Even47Numerics
open EvenSeparatorInsertion C46TruncatedShore
open scoped Classical BigOperators
set_option autoImplicit false

private theorem degree_card {n : Nat} (G : Graph n) (A : Finset (Fin n)) (x : Fin n) :
    G.degreeIn A.toList x=(A.filter (G.Adj x)).card := by
  classical
  unfold Graph.degreeIn
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (A.nodup_toList.filter _),
    List.toFinset_filter,toList_toFinset]
  simp only [decide_eq_true_eq]

private theorem union_perm {n : Nat} (A S : List (Fin n)) (once : (A++S).Nodup) :
    (A.toFinset∪S.toFinset).toList.Perm (A++S) := by
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) once).mpr
  intro x
  simp

private theorem path41 {n r : Nat} (G : Graph n) {A S : Finset (Fin n)} (T : Truncation A S r)
    (order : A.card+r=41)
    (closed : ∀ H : SimpleGraph T.Vertices,T.graph G≤H →
      (¬ ∀ x y : T.Vertices,x≠y → H.Adj x y) →
      ∃ x y : T.Vertices,x≠y ∧ ¬H.Adj x y ∧ 42≤H.degree x+H.degree y)
    (a b : T.Vertices) (ne : a≠b) : ∃ P : G.SimplePath 40 a.val b.val,∀ j,P.vertex j∈T.carrier := by
  classical
  have sized : Fintype.card T.Vertices=41 := T.order.trans order
  obtain ⟨W⟩ := HamiltonConnectedClosure.prescribed (T.graph G) (by omega) a b ne (by
    intro H covered incomplete
    obtain ⟨x,y,diff,absent,budget⟩ := closed H covered incomplete
    exact ⟨x,y,diff,absent,by omega⟩)
  let label : Fin 41→Fin n := fun i=>(W.vertex (Fin.cast sized.symm i)).val
  have distinct : Function.Injective label := by
    intro i j eq
    have same := W.vertex.injective (Subtype.ext eq)
    exact Fin.ext (congrArg (fun j : Fin (Fintype.card T.Vertices)=>j.val) same)
  have firstAt : label 0=a.val := congrArg Subtype.val W.starts
  have lastAt : label (Fin.last 40)=b.val := by
    have eq : Fin.cast sized.symm (Fin.last 40)=⟨Fintype.card T.Vertices-1,by omega⟩ := Fin.ext (by simp;omega)
    unfold label
    rw [eq,W.ends]
  have linked (i : Fin 40) : G.Adj (label i.castSucc) (label i.succ) := by
    have room : i.val+1<Fintype.card T.Vertices := by have := i.isLt;omega
    exact W.edge i.val room
  exact ⟨⟨label,distinct,firstAt,lastAt,linked⟩,fun i=>mem_toList.mp (W.vertex (Fin.cast sized.symm i)).property⟩

private theorem join {n r : Nat} (G : Graph n) {A S : Finset (Fin n)} (T : Truncation A S r)
    (order : A.card+r=41)
    (closed : ∀ H : SimpleGraph T.Vertices,T.graph G≤H →
      (¬ ∀ x y : T.Vertices,x≠y → H.Adj x y) →
      ∃ x y : T.Vertices,x≠y ∧ ¬H.Adj x y ∧ 42≤H.degree x+H.degree y)
    (a b x : Fin n) (aT : a∈T.picked) (bT : b∈T.picked) (fresh : x∉T.carrier)
    (ne : a≠b) (xa : G.Adj x a) (xb : G.Adj x b) : ExteriorBlockReduction.ContainsExact G 42 := by
  classical
  let alpha : T.Vertices := ⟨a,mem_toList.mpr (mem_union_right A aT)⟩
  let beta : T.Vertices := ⟨b,mem_toList.mpr (mem_union_right A bT)⟩
  obtain ⟨P,onP⟩ := path41 G T order closed alpha beta (fun eq=>ne (congrArg Subtype.val eq))
  let first := Graph.SimplePath.one (G.symmetric xb)
  have away (i : Fin 2) : first.vertex i≠a := by
    fin_cases i
    · exact ne.symm
    change x≠a
    exact fun eq=>fresh (eq.symm ▸ mem_union_right A aT)
  let Q := first.snoc a away xa
  apply G.cycle_of_two_paths P Q (by decide) (by decide)
  intro i j early before eq
  have cases : j.val=0 ∨ j.val=1 := by omega
  rcases cases with atB|atX
  · have labelB : Q.vertex j=b := by
      have same : j=0 := Fin.ext atB
      subst j
      rfl
    have fixed := P.injective (eq.trans (labelB.trans P.last.symm))
    have value := congrArg (fun k : Fin 41=>k.val) fixed
    change i.val=40 at value
    omega
  have labelX : Q.vertex j=x := by
    have same : j=1 := Fin.ext atX
    subst j
    rfl
  exact fresh ((eq.trans labelX) ▸ onP i)

theorem bound {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {d r budget capB rawCap goal : Nat}
    (degree : ∀ x∈A,d≤G.degreeIn (A++S++B) x)
    (verified : C42ClosureNumbers.Crossing A.length r S.length d budget)
    (right : G.edgeCountIn (S++B)≤capB) (raw : G.edgeCountIn B≤rawCap)
    (price : capB+pairs (A++S).length-pairs S.length-(budget+1)≤goal)
    (sparse : pairs (A++S).length+rawCap+B.length*(S.length-r+1)≤goal)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 42) :
    G.edgeCountIn (A++S++B)≤goal := by
  classical
  by_contra! above
  have below : EvenSeparatorDeficit.deficit G A S≤budget := by
    by_contra! excessive
    exact (not_lt_of_ge ((EvenSeparatorDeficit.bound G A S B once noCross right excessive).trans price)) above
  obtain ⟨onceSides,onceB,sideB⟩ := List.nodup_append.mp once
  obtain ⟨onceA,onceS,sideS⟩ := List.nodup_append.mp onceSides
  let U := A.toFinset
  let V := S.toFinset
  have sizeU : U.card=A.length := List.toFinset_card_of_nodup onceA
  have sizeV : V.card=S.length := List.toFinset_card_of_nodup onceS
  have apart : Disjoint U V := Finset.disjoint_left.mpr (fun x hx hy=>
    sideS x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl)
  have low (x : Fin n) (hx : x∈U) : d≤G.degreeIn (U∪V).toList x := by
    have inA : x∈A := List.mem_toFinset.mp hx
    have enough := degree x inA
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G B x (noCross x inA),Nat.add_zero] at enough
    have agree : G.degreeIn (U∪V).toList x=G.degreeIn (A++S) x :=
      (union_perm A S onceSides).countP_eq _
    rwa [agree]
  have missed : (∑ v∈V,(EvenSeparatorInsertion.missed G U v).card)≤budget := by
    change (EdgeDeficitBudget.missing G).edgeCountIn A+(∑ v∈V,(EvenSeparatorInsertion.missed G U v).card)≤budget at below
    omega
  obtain ⟨total,space,big,outer,ranked⟩ := verified
  obtain ⟨T,closed⟩ := prepare (target:=42) (r:=r) (d:=d) (budget:=budget) G U V apart
    (by simpa only [sizeV] using space) low missed
    (by simpa only [sizeV] using big) (by simpa only [sizeU] using outer)
    (fun i=>by simpa only [sizeU,sizeV] using ranked i)
  have exactOrder : U.card+r=41 := by rwa [sizeU]
  have limited (x : Fin n) (onB : x∈B) : (T.picked.filter (G.Adj x)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨aT,xa⟩ := mem_filter.mp ha
    obtain ⟨bT,xb⟩ := mem_filter.mp hb
    by_contra ne
    have fresh : x∉T.carrier := by
      intro carrier
      apply sideB x _ x onB rfl
      rcases mem_union.mp carrier with inA|inT
      · exact List.mem_append_left _ (List.mem_toFinset.mp inA)
      exact List.mem_append_right _ (List.mem_toFinset.mp (T.picked_subset inT))
    exact avoid (join G T exactOrder closed a b x aT bT fresh ne xa xb)
  have row (x : Fin n) (onB : x∈B) : G.degreeIn S x≤S.length-r+1 := by
    let W := V\T.picked
    have split : V=T.picked∪W := by
      ext y
      simp only [W,mem_union,mem_sdiff]
      exact ⟨fun mem=>by by_cases old : y∈T.picked <;> tauto,fun h=>h.elim (fun old=>T.picked_subset old) And.left⟩
    have wCard : W.card=S.length-r := by
      unfold W
      rw [card_sdiff,inter_eq_left.mpr T.picked_subset,T.picked_card,sizeV]
    have transpose : V.toList.Perm S := (List.perm_ext_iff_of_nodup V.nodup_toList onceS).mpr (by simp [V])
    have agree : G.degreeIn S x=G.degreeIn V.toList x := (transpose.countP_eq _).symm
    rw [agree,degree_card]
    have union := card_union_le (T.picked.filter (G.Adj x)) (W.filter (G.Adj x))
    have estimate := card_le_card (filter_subset (G.Adj x) W)
    have localPay := limited x onB
    have subset : V.filter (G.Adj x)⊆T.picked.filter (G.Adj x)∪W.filter (G.Adj x) := by
      intro y selected
      obtain ⟨side,adj⟩ := mem_filter.mp selected
      by_cases onT : y∈T.picked
      · exact mem_union_left _ (mem_filter.mpr ⟨onT,adj⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨side,onT⟩,adj⟩)
    have counted := card_le_card subset
    omega
  have payB := CutEdgeBudget.row_sum_le B (G.degreeIn S) (S.length-r+1) row
  have partition := G.edgeCountIn_append (A++S) B
  rw [CutEdgeBudget.cross_symmetric] at partition
  have sameSum : (B.map (G.degreeIn (A++S))).sum=(B.map (G.degreeIn S)).sum := by
    congr 1
    apply List.map_congr_left
    intro x onB
    have noA : ∀ y∈A,¬G.Adj x y := fun y hy hit=>noCross y hy x onB (G.symmetric hit)
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G A x noA,Nat.zero_add]
  rw [sameSum] at partition
  have pairCap : G.edgeCountIn (A++S)≤pairs (A++S).length := by
    have exactCount := EdgeDeficitBudget.edges_partition G (A++S) onceSides
    rw [Even47GraphCaps.pairs_eq_choose]
    omega
  omega

theorem engine {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {d h capB rawCap goal : Nat}
    (degree : ∀ x∈A,d≤G.degreeIn (A++S++B) x)
    (verified : C42ClosureNumbers.Crossing A.length (41-A.length) S.length d h)
    (right : G.edgeCountIn (S++B)≤capB) (raw : G.edgeCountIn B≤rawCap)
    (price : capB+pairs (A++S).length-pairs S.length-(h+1)≤goal)
    (sparse : pairs (A++S).length+rawCap+B.length*(S.length-(41-A.length)+1)≤goal)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 42) : G.edgeCountIn (A++S++B)≤goal :=
  bound G A S B once noCross degree verified right raw price sparse avoid

#print axioms bound
#print axioms engine
end Erdos556External.TeamC42CrossingPaid
