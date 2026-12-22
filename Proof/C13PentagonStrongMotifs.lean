module
import all C13ColourAfterOrder40

/-! Christian Hissibini, private. Recruit the four three-edge motifs
used for the strong cut between two actual disjoint pentagons. -/
namespace Erdos556External.C13PentagonStrongMotifs

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C13PentagonAlignment (pair consecutive)
open C13RimCutContacts (count independent symmetric)
open RamseyC9 (cycleStep)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

private def position (a : Fin 5) (reverse : Bool) (i : Fin 5) : Fin 5 :=
  if reverse then cycleStep a (5-i.val) else cycleStep a i.val

private theorem bijective : ∀ a reverse,Function.Bijective (position a reverse) := by decide +kernel

private theorem stays : ∀ a s i j,consecutive (position a s i) (position a s j)=consecutive i j := by
  decide +kernel

private theorem zero : ∀ a s,position a s 0=a := by decide +kernel

private theorem anchorPair : ∀ a s,position a s 1∈pair a ∧ position a s 4∈pair a := by decide +kernel

private theorem labels : ∀ a b i j : Fin 5,i≠a→j∉pair b→
  ∃ u v : Bool,∃ p q : Fin 5,(p=1 ∨ p=2) ∧ (q=0 ∨ q=2) ∧
    position a u p=i ∧ position b v q=j := by decide +kernel

private theorem onRim {n : Nat} {G : Graph n} (R : Rim G 5) (i j : Fin 5)
    (step : consecutive i j=true) : G.adj (R.vertices i) (R.vertices j)=true := by
  rcases Bool.or_eq_true_iff.mp step with fwd|back
  · exact R.follows i j (congrArg Fin.val (beq_iff_eq.mp fwd).symm)
  exact (G.symm _ _).trans (R.follows j i (congrArg Fin.val (beq_iff_eq.mp back).symm))

private def turn {n : Nat} {G : Graph n} (R : Rim G 5) (a : Fin 5) (reverse : Bool) : Rim G 5 :=
  ⟨⟨R.vertices ∘ position a reverse,R.vertices.injective.comp (bijective a reverse).1⟩,fun i j step=>by
    apply onRim R
    rw [stays]
    unfold consecutive
    have eq : cycleStep i 1=j := Fin.ext step.symm
    simp [eq]⟩

private theorem range_turn {n : Nat} {G : Graph n} (R : Rim G 5) (a : Fin 5) (r : Bool) :
    Set.range (turn R a r).vertices=Set.range R.vertices := by
  ext x
  constructor
  · rintro ⟨i,eq⟩
    exact ⟨position a r i,eq⟩
  rintro ⟨i,eq⟩
  obtain ⟨j,h⟩ := (bijective a r).2 i
  exact ⟨j,(congrArg R.vertices h).trans eq⟩

structure Motif {n : Nat} {G : Graph n} (R S : Rim G 5) where
  left : Rim G 5
  right : Rim G 5
  sameLeft : Set.range left.vertices=Set.range R.vertices
  sameRight : Set.range right.vertices=Set.range S.vertices
  first : G.adj (left.vertices 0) (right.vertices 1)=true
  last : G.adj (left.vertices 0) (right.vertices 4)=true
  i : Fin 5
  j : Fin 5
  leftLabel : i=1 ∨ i=2
  rightLabel : j=0 ∨ j=2
  extra : G.adj (left.vertices i) (right.vertices j)=true

theorem recruit {n : Nat} (G : Graph n) (R S : Rim G 5) (short : MissingShorterOdd G 5)
    (apart : Disjoint (Set.range R.vertices) (Set.range S.vertices)) (rich : 6 ≤ count R S) :
    Nonempty (Motif R S) := by
  classical
  have leftBound (i : Fin 5) : (touches S (R.vertices i)).card ≤ 2 := by
    apply at_most_two_contacts G S (by decide) (by decide) short
    intro j eq
    exact Set.disjoint_left.mp apart ⟨i,rfl⟩ ⟨j,eq⟩
  have rightBound (j : Fin 5) : (touches R (S.vertices j)).card ≤ 2 := by
    apply at_most_two_contacts G R (by decide) (by decide) short
    intro i eq
    exact Set.disjoint_left.mp apart ⟨i,eq⟩ ⟨j,rfl⟩
  obtain ⟨x,double⟩ : ∃ i : Fin 5, (touches S (R.vertices i)).card=2 := by
    by_contra! none
    have one : ∀ i : Fin 5,(touches S (R.vertices i)).card ≤ 1 := fun i=>by have := leftBound i;have := none i;omega
    have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>one i)
    have limit : count R S ≤ 5 := by simpa [count] using total
    omega
  have noTriangles : ¬G.ContainsCycle 3 := short 3 (by decide) (by decide)
  have stable (i : Fin 5) (hi : i∈touches S (R.vertices x)) (j : Fin 5) (hj : j∈touches S (R.vertices x)) :
      consecutive i j=false := by
    apply Bool.eq_false_of_not_eq_true
    intro c
    rcases Bool.or_eq_true_iff.mp c with ab|ba
    · exact (independent G S _ noTriangles i hi) ((beq_iff_eq.mp ab).symm ▸ hj)
    exact (independent G S _ noTriangles j hj) ((beq_iff_eq.mp ba).symm ▸ hi)
  obtain ⟨y,centre⟩ := (earOld% C13PentagonAlignment Erdos556External.C13PentagonAlignment.pair_of_stable)
    (touches S (R.vertices x)) double stable
  obtain ⟨j,hj,i,hit⟩ : ∃ j∉pair y,∃ i,G.adj (R.vertices i) (S.vertices j)=true := by
    by_contra! missing
    have bound (j : Fin 5) : (touches R (S.vertices j)).card ≤ if j∈pair y then 2 else 0 := by
      by_cases inside : j∈pair y
      · simpa only [inside,ite_true] using rightBound j
      simp only [inside,ite_false]
      apply Nat.le_of_eq
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact missing j inside i ((touches_iff R _ _).mp hi)
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>bound j)
    have two : ∀ y : Fin 5,(pair y).card=2 := by decide +kernel
    rw [←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Finset.filter_mem_eq_inter,Finset.univ_inter,two] at sum
    change count S R ≤ 2*2 at sum
    rw [symmetric] at sum
    omega
  have ne : i≠x := by
    intro same
    rw [same] at hit
    have belong : j∈touches S (R.vertices x) := (touches_iff S _ _).mpr ((G.symm _ _).trans hit)
    exact hj (centre.symm ▸ belong)
  obtain ⟨u,v,p,q,hp,hq,px,qy⟩ := labels x y i j ne hj
  let R' := turn R x u
  let S' := turn S y v
  have xZero : R'.vertices 0=R.vertices x := congrArg R.vertices (zero x u)
  have cross {k : Fin 5} (hk : position y v k∈pair y) :
      G.adj (R'.vertices 0) (S'.vertices k)=true := by
    rw [xZero]
    exact (G.symm _ _).trans ((touches_iff S _ _).mp (centre ▸ hk))
  have extra : G.adj (R'.vertices p) (S'.vertices q)=true := by
    change G.adj (R.vertices (position x u p)) (S.vertices (position y v q))=true
    rwa [px,qy]
  exact ⟨⟨R',S',range_turn _ _ _,range_turn _ _ _,cross (anchorPair y v).1,cross (anchorPair y v).2,
    p,q,hp,hq,extra⟩⟩

#print axioms recruit
end Erdos556External.C13PentagonStrongMotifs
