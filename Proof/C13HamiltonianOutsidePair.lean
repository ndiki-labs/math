module
import all C13HamiltonianRimChord

/-! Christian Hissibini, private. For a cycle omitting an adjacent
pair, the maximum possible sum of their degrees forces the whole
graph to be bipartite if the cycle one vertex longer is absent. -/
namespace Erdos556External.C13HamiltonianOutsidePair

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add cycleRotation_injective)
open ExteriorBlockReduction
open C13PathsOnDisjointSets (On)
open scoped Classical
set_option autoImplicit false

private noncomputable def touches {n m : Nat} (G : Graph n) (R : Rim G m) (x : Fin n) :
    Finset (Fin m) :=
  Finset.univ.filter (fun i=>(relation G).Adj x (R.vertices i))

private theorem contact {n m : Nat} {G : Graph n} {R : Rim G m} {x : Fin n} {i : Fin m} :
    i∈touches G R x ↔ (relation G).Adj x (R.vertices i) := by simp [touches]

private theorem degree {n m : Nat} (G : Graph n) (R : Rim G m) (x : Fin n) :
    (relation G).degreeIn ((List.finRange m).map R.vertices) x=(touches G R x).card := by
  classical
  unfold RamseyC9.Graph.degreeIn
  rw [List.countP_map,List.countP_eq_length_filter]
  let p (i : Fin m) := decide ((relation G).Adj x (R.vertices i))
  have nd := (List.nodup_finRange m).filter p
  change ((List.finRange m).filter p).length=(touches G R x).card
  rw [←List.toFinset_card_of_nodup nd,List.toFinset_filter]
  have eq : (List.finRange m).toFinset=Finset.univ := by ext i;simp
  rw [eq]
  simp only [touches,p,decide_eq_true_eq]

private theorem range_plus_two {n m : Nat} (G : Graph n) (R : Rim G m) (size : n=m+2)
    (x y : Fin n) (distinct : x≠y) (xOff : x∉Set.range R.vertices) (yOff : y∉Set.range R.vertices) :
    (List.finRange n).Perm ([x,y]++(List.finRange m).map R.vertices) := by
  classical
  obtain ⟨L,once,away,allAway,permutation,total⟩ :=
    RamseyC9.Graph.partition_around R.vertices R.vertices.injective
  have xWhere := allAway x (fun i eq=>xOff ⟨i,eq.symm⟩)
  have yWhere := allAway y (fun i eq=>yOff ⟨i,eq.symm⟩)
  have ld : L.length=2 := by omega
  have exterior : L.Perm [x,y] := by
    cases L with
    | nil => simp at ld
    | cons u rest =>
      cases rest with
      | nil => simp at ld
      | cons v tail =>
        have gone : tail=[] := List.length_eq_zero_iff.mp (by
          change tail.length+1+1=2 at ld
          omega)
        subst tail
        simp only [List.mem_cons,List.not_mem_nil,or_false] at xWhere yWhere
        rcases xWhere with xu|xv <;> rcases yWhere with yu|yv
        · exact (distinct (xu.trans yu.symm)).elim
        · rw [←xu,←yv]
        · rw [←yu,←xv]
          exact List.Perm.swap _ _ _
        exact (distinct (xv.trans yv.symm)).elim
  exact permutation.trans (exterior.append_right _)

private def solo {n : Nat} (G : Graph n) (x : Fin n) : On (relation G) 0 x x {x} :=
  ⟨⟨fun _=>x,fun i j _=>(Fin.eq_zero i).trans (Fin.eq_zero j).symm,rfl,rfl,fun i=>Fin.elim0 i⟩,
    fun _=>rfl⟩

private theorem noNext {n m : Nat} (G : Graph n) (R : Rim G m) (long : 3≤m)
    (x : Fin n) (off : x∉Set.range R.vertices) (absent : ¬G.ContainsCycle (m+1)) :
    ∀ i∈touches G R x,cycleStep i 1∉touches G R x := by
  intro i hi ni
  let j := cycleStep i 1
  have turn : cycleStep j (m-1)=i := by
    dsimp [j]
    rw [cycleStep_add,show 1+(m-1)=m by omega]
    apply Fin.ext
    change (i.val+m)%m=i.val
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
  obtain ⟨P⟩ := C13PathsOnDisjointSets.rim G R (show m-1<m by omega)
    (Or.inl turn)
  let Q := C13PathsOnDisjointSets.connect P (solo G x)
    (Set.disjoint_left.mpr (fun y hy eq=>off (eq ▸ hy))) ((relation G).symmetric (contact.mp hi))
  have cycle := C13PathsOnDisjointSets.closes G Q (contact.mp ni)
  have eqSize : m-1+1+0+1=m+1 := by omega
  exact absent (eqSize ▸ cycle)

private theorem noTwo {n m : Nat} (G : Graph n) (R : Rim G m) (long : 3≤m)
    (x y : Fin n) (different : x≠y) (xOutside : x∉Set.range R.vertices) (yOutside : y∉Set.range R.vertices)
    (join : (relation G).Adj x y) (absent : ¬G.ContainsCycle (m+1)) :
    ∀ i∈touches G R x,cycleStep i 2∉touches G R y := by
  intro i hi ni
  let j := cycleStep i 2
  have turn : cycleStep j (m-2)=i := by
    dsimp [j]
    rw [cycleStep_add,show 2+(m-2)=m by omega]
    apply Fin.ext
    change (i.val+m)%m=i.val
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
  obtain ⟨P⟩ := C13PathsOnDisjointSets.rim G R (show m-2<m by omega)
    (Or.inl turn)
  let Q := C13PathsOnDisjointSets.connect P (solo G x)
    (Set.disjoint_left.mpr (fun z hz eq=>xOutside (eq ▸ hz))) ((relation G).symmetric (contact.mp hi))
  let T := C13PathsOnDisjointSets.connect Q (solo G y)
    (Set.disjoint_left.mpr (by
      intro z hz eq
      rcases hz with inside|fixed
      · exact yOutside (eq ▸ inside)
      exact different (fixed.symm.trans eq))) join
  have cycle := C13PathsOnDisjointSets.closes G T (contact.mp ni)
  have eqSize : m-2+1+0+1+0+1=m+1 := by omega
  exact absent (eqSize ▸ cycle)

private theorem shift_count {m : Nat} (S : Finset (Fin m)) (long : 0<m)
    (rules : ∀ i∈S,cycleStep i 1∉S) :
    2*S.card≤m ∧ (2*S.card=m→∀ i,(i∈S ↔ cycleStep i 1∉S)) := by
  classical
  let step (i : Fin m) := cycleStep i 1
  have perm : Function.Bijective step := by
    let a : Fin m := ⟨1%m,Nat.mod_lt _ long⟩
    have label (i : Fin m) : step i=cycleStep a i.val := by
      apply Fin.ext
      change (i.val+1)%m=(1%m+i.val)%m
      rw [Nat.mod_add_mod,Nat.add_comm]
    apply Finite.injective_iff_bijective.mp
    intro x y eq
    exact cycleRotation_injective a ((label x).symm.trans (eq.trans (label y)))
  let E := (Equiv.ofBijective step perm).toEmbedding
  let T := S.map E
  have separated : Disjoint S T := Finset.disjoint_left.mpr (by
    intro i hi ht
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp ht
    exact rules j hj hi)
  have both : (S∪T).card=2*S.card := by
    rw [Finset.card_union_of_disjoint separated]
    change S.card+(S.map E).card=2*S.card
    rw [Finset.card_map]
    omega
  have cap := Finset.card_le_card (Finset.subset_univ (S∪T))
  rw [both,Finset.card_univ,Fintype.card_fin] at cap
  refine ⟨cap,fun equality i=>⟨rules i,?_⟩⟩
  intro nextOutside
  have all : S∪T=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [both,equality,Finset.card_univ,Fintype.card_fin])
  have nextMem : step i∈S∪T := all.symm ▸ Finset.mem_univ _
  obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp ((Finset.mem_union.mp nextMem).resolve_left nextOutside)
  exact (perm.1 eq) ▸ hj

theorem cap {n m : Nat} (G : Graph n) (R : Rim G m) (size : n=m+2) (long : 3≤m)
    (x y : Fin n) (distinct : x≠y) (xOff : x∉Set.range R.vertices) (yOff : y∉Set.range R.vertices)
    (xy : (relation G).Adj x y) (absent : ¬G.ContainsCycle (m+1))
    (nonbip : ¬(relation G).Bipartite) :
    (relation G).degreeIn (List.finRange n) x+(relation G).degreeIn (List.finRange n) y≤n-1 := by
  classical
  let H := relation G
  let A := touches G R x
  let B := touches G R y
  have all := range_plus_two G R size x y distinct xOff yOff
  have onPairX : H.degreeIn [x,y] x=1 := by
    have link : H.Adj x y := xy
    simp [RamseyC9.Graph.degreeIn,H.loopless x,link]
  have onPairY : H.degreeIn [x,y] y=1 := by
    have link : H.Adj y x := H.symmetric xy
    simp [RamseyC9.Graph.degreeIn,H.loopless y,link]
  have creditX : H.degreeIn (List.finRange n) x=A.card+1 := by
    have list := all.countP_eq (fun z=>decide (H.Adj x z))
    change H.degreeIn (List.finRange n) x=H.degreeIn ([x,y]++(List.finRange m).map R.vertices) x at list
    rw [list,H.degreeIn_append,onPairX]
    change 1+(relation G).degreeIn ((List.finRange m).map R.vertices) x=A.card+1
    rw [degree G R x,Nat.add_comm]
  have creditY : H.degreeIn (List.finRange n) y=B.card+1 := by
    have list := all.countP_eq (fun z=>decide (H.Adj y z))
    change H.degreeIn (List.finRange n) y=H.degreeIn ([x,y]++(List.finRange m).map R.vertices) y at list
    rw [list,H.degreeIn_append,onPairY]
    change 1+(relation G).degreeIn ((List.finRange m).map R.vertices) y=B.card+1
    rw [degree G R y,Nat.add_comm]
  have aCap := shift_count A (show 0<m by omega) (noNext G R long x xOff absent)
  have bCap := shift_count B (show 0<m by omega) (noNext G R long y yOff absent)
  rw [creditX,creditY]
  by_contra! tooMuch
  have countA : 2*A.card=m := by omega
  have countB : 2*B.card=m := by omega
  have alternatesA := aCap.2 countA
  have alternatesB := bCap.2 countB
  have aB : Disjoint A B := Finset.disjoint_left.mpr (by
    intro i ha hb
    have missing := (alternatesB i).mp hb
    have next (v : Fin m) : cycleStep (cycleStep v 1) 1=cycleStep v 2 := cycleStep_add _ _ _
    have present := (alternatesB (cycleStep i 1)).mpr
    have forced : cycleStep (cycleStep i 1) 1∈B := Classical.byContradiction (fun no=>missing (present no))
    exact noTwo G R long x y distinct xOff yOff xy absent i ha (next i ▸ forced))
  have bothA : A∪B=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint aB,Finset.card_univ,Fintype.card_fin]
    omega
  have in_other (i : Fin m) : i∉A → i∈B :=
    fun no=>(Finset.mem_union.mp (bothA.symm ▸ Finset.mem_univ i)).resolve_left no
  have classify {u : Fin n} (offX : u≠x) (offY : u≠y) : ∃ i,R.vertices i=u := by
    have listed := all.mem_iff.mp (List.mem_finRange u)
    obtain ⟨i,_,eq⟩ := List.mem_map.mp ((List.mem_append.mp listed).resolve_left (by simp [offX,offY]))
    exact ⟨i,eq⟩
  have insideOpposite (i j : Fin m) (e : H.Adj (R.vertices i) (R.vertices j)) :
      ¬(i∈A ↔ j∈A) := by
    intro same
    have ne : i≠j := fun eq=>H.loopless (R.vertices i) (eq.symm ▸ e)
    let p (i : Fin m) := cycleStep i (m-1)
    have pNext (i : Fin m) : cycleStep (p i) 1=i := by
      dsimp [p]
      rw [cycleStep_add,show m-1+1=m by omega]
      exact Fin.ext (by change (i.val+m)%m=i.val;rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt])
    have flip (i : Fin m) : p i∈A ↔ i∉A := by simpa only [pNext] using alternatesA (p i)
    by_cases yes : i∈A
    · have left : p i∈B := in_other _ (fun h=>(flip i).mp h yes)
      have right : p j∈B := in_other _ (fun h=>(flip j).mp h (same.mp yes))
      exact absent (C13HamiltonianRimChord.closes G R long i j ne e y yOff (contact.mp left) (contact.mp right))
    have left := (flip i).mpr yes
    have right := (flip j).mpr (fun h=>yes (same.mpr h))
    exact absent (C13HamiltonianRimChord.closes G R long i j ne e x xOff (contact.mp left) (contact.mp right))
  let colour (u : Fin n) := if x₀ : u=x then false else if y₀ : u=y then true else
    decide (Classical.choose (classify x₀ y₀)∈A)
  have first : colour x=false := by simp [colour]
  have second : colour y=true := by simp [colour,distinct.symm]
  have other (i : Fin m) : colour (R.vertices i)=decide (i∈A) := by
    have neX : R.vertices i≠x := fun h=>xOff ⟨i,h⟩
    have neY : R.vertices i≠y := fun h=>yOff ⟨i,h⟩
    dsimp only [colour]
    rw [dite_eq_right neX,dite_eq_right neY]
    rw [R.vertices.injective (Classical.choose_spec (classify neX neY))]
  apply nonbip ⟨colour,?_⟩
  have fromX (t : Fin n) (edge : H.Adj x t) : colour t=true := by
    by_cases eq : t=y
    · exact eq.symm ▸ second
    have different : t≠x := fun h=>H.loopless x (h ▸ edge)
    obtain ⟨i,rfl⟩ := classify different eq
    rw [other]
    exact decide_eq_true (contact.mpr edge)
  have fromY (t : Fin n) (edge : H.Adj y t) : colour t=false := by
    by_cases eq : t=x
    · exact eq.symm ▸ first
    have away : t≠y := fun h=>H.loopless y (h ▸ edge)
    obtain ⟨i,rfl⟩ := classify eq away
    rw [other]
    exact decide_eq_false (fun inA=>Finset.disjoint_left.mp aB inA (contact.mpr edge))
  intro u v edge equal
  by_cases ux : u=x
  · subst u
    exact Bool.false_ne_true (first.symm.trans (equal.trans (fromX v edge)))
  by_cases uy : u=y
  · subst u
    exact Bool.false_ne_true ((second.symm.trans (equal.trans (fromY v edge))).symm)
  by_cases vx : v=x
  · subst v
    exact Bool.false_ne_true (first.symm.trans (equal.symm.trans (fromX u (H.symmetric edge))))
  by_cases vy : v=y
  · subst v
    exact Bool.false_ne_true ((second.symm.trans (equal.symm.trans (fromY u (H.symmetric edge)))).symm)
  obtain ⟨i,rfl⟩ := classify ux uy
  obtain ⟨j,rfl⟩ := classify vx vy
  rw [other,other] at equal
  exact insideOpposite i j edge (by simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp equal)

#print axioms cap
end Erdos556External.C13HamiltonianOutsidePair
