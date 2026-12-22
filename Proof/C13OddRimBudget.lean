module
import all C13ShortestOddRim
import all ActualMantelCore
import all C12RimCounting
import all RamseyC12.PrivateBudget
import all RamseyC12.Cuts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Find

/-! Christian Hissibini, private. The cut budget on the actual dense
block used to exclude large odd girth in the C13 proof. -/
namespace Erdos556External.C13OddRimBudget

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13ShortestOddRim
set_option autoImplicit false
set_option maxRecDepth 16384

theorem physical {n k : Nat} (G : Graph n) (r : Rim G k) (odd : k%2=1)
    (large : 5≤k) (shorter : MissingShorterOdd G k)
    (cap : Nat) (outsideBound : ∀ H : Graph (n-k), MissingShorterOdd H k → H.edgeCount≤cap) :
    G.edgeCount≤2*n-k+cap := by
  classical
  let C := (List.finRange k).map r.vertices
  let U := (List.finRange n).filter (fun x=>decide (outside r x))
  have fresh (x : Fin n) (mem : x∈U) : outside r x :=
    of_decide_eq_true (List.mem_filter.mp mem).2
  have partition (x : Fin n) : x∈C ∨ x∈U := by
    by_cases was : ∃ i,r.vertices i=x
    · obtain ⟨i,atX⟩ := was
      exact Or.inl (List.mem_map.mpr ⟨i,List.mem_finRange _,atX⟩)
    have isOut : outside r x := fun i equal=>was ⟨i,equal⟩
    exact Or.inr (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true isOut⟩)
  have apart (x : Fin n) (inU : x∈U) (y : Fin n) (inC : y∈C) : x≠y := by
    intro same
    obtain ⟨i,_,rAt⟩ := List.mem_map.mp inC
    exact fresh x inU i (rAt.trans same.symm)
  have Uonce : U.Nodup := (List.nodup_finRange n).filter _
  have Conce : C.Nodup := (List.nodup_finRange k).map r.vertices.injective
  have cover : (U++C).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨Uonce,Conce,apart⟩)
      (List.nodup_finRange n)).mpr
    intro x
    exact ⟨fun _=>List.mem_finRange _,fun _=>List.mem_append.mpr (partition x).symm⟩
  have nSplit : U.length+k=n := by
    have eq := cover.length_eq
    simpa only [List.length_append,List.length_finRange,C,List.length_map] using eq
  have lengthU : U.length=n-k := by omega
  have extBound : G.edgeCountIn U≤cap := by
    obtain ⟨f,once,exactCount⟩ := G.induced_from_list U Uonce
    let Q := G.induced f once
    have hfree : MissingShorterOdd Q k := by
      intro j parity smaller
      rintro ⟨e,onceE,links⟩
      exact shorter j parity smaller ⟨f ∘ e,once.comp onceE,links⟩
    have isolated (s : Nat) (eq : s=n-k) (J : Graph s) (free : MissingShorterOdd J k) :
        J.edgeCount≤cap := by subst s;exact outsideBound J free
    rw [←exactCount]
    exact isolated U.length lengthU Q hfree
  have across : G.cutCount U C ≤ 2*(n-k) := by
    have bound := sum_map_le U (G.degreeIn C) (fun _=>2) (by
      intro x hx
      rw [C12RimCounting.attachment_count G r x]
      exact at_most_two_contacts G r odd large shorter x (fresh x hx))
    have sumConst (ys : List (Fin n)) : (ys.map (fun _=>(2:Nat))).sum=2*ys.length := by
      induction ys with
      | nil => simp
      | cons y ys ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
        omega
    rw [sumConst,lengthU] at bound
    exact bound
  have interior := rim_ceiling G r odd shorter
  have equal := G.edgeCountIn_induced r.vertices r.vertices.injective (List.finRange k)
  rw [Graph.edgeCountIn_finRange] at equal
  change (G.induced r.vertices r.vertices.injective).edgeCount=G.edgeCountIn C at equal
  rw [equal] at interior
  have whole := (G.edgeCountIn_perm cover).symm
  rw [Graph.edgeCountIn_finRange,G.edgeCountIn_append] at whole
  omega

theorem triangle_free_of_no_three {n : Nat} (G : Graph n) (none : ¬G.ContainsCycle 3) :
    G.TriangleFree := by
  intro u v w uv vw
  cases wv : G.adj w u
  · rfl
  exfalso
  apply none
  have first : u≠v := by intro same;subst v;simp [G.loopless] at uv
  have second : v≠w := by intro same;subst w;simp [G.loopless] at vw
  have third : w≠u := by intro same;subst u;simp [G.loopless] at wv
  let labels : Fin 3→Fin n := ![u,v,w]
  have once : Function.Injective labels := by
    intro x y equal
    fin_cases x <;> fin_cases y <;> simp [labels] at equal <;>
      first | rfl | exact (first equal).elim | exact (first equal.symm).elim |
        exact (second equal).elim | exact (second equal.symm).elim |
        exact (third equal).elim | exact (third equal.symm).elim
  refine ⟨labels,once,?_⟩
  intro i j step
  have next : Erdos556.next i=j := Fin.ext step.symm
  rw [←next]
  fin_cases i
  · exact uv
  · exact vw
  exact wv

def manuscriptFloor (b : Nat) : Nat :=
  ([323,325,326,337,347,356,364,371,377,382,386,389,391,392] : List Nat)[b-36]?.getD 0

private theorem largeTable : ∀ b k : Fin 50,36≤b.val → 15≤k.val → k.val≤b.val →
    2*b.val-k.val+(b.val-k.val)*(b.val-k.val)/4<manuscriptFloor b.val := by decide +kernel

theorem excludes_large_odd_girth {b k : Nat} (G : Graph b) (r : Rim G k)
    (lo : 36≤b) (hi : b≤49) (large : 15≤k) (odd : k%2=1)
    (shorter : MissingShorterOdd G k) (dense : manuscriptFloor b≤G.edgeCount) : False := by
  have fits : k≤b := by simpa using Fintype.card_le_of_injective r.vertices r.vertices.injective
  have payment := physical G r odd (by omega) shorter ((b-k)*(b-k)/4) fun H free=>
    ActualMantelCore.edge_bound H (triangle_free_of_no_three H (free 3 (by decide) (by omega)))
  have bound := largeTable ⟨b,by omega⟩ ⟨k,by omega⟩ lo large fits
  change 2*b-k+(b-k)*(b-k)/4<manuscriptFloor b at bound
  omega


theorem triangle_free_odd_ceiling {n : Nat} (G : Graph n) (triangleFree : G.TriangleFree)
    (oddCycle : ∃ j, 3≤j ∧ j%2=1 ∧ G.ContainsCycle j) :
    G.edgeCount≤(n-1)*(n-1)/4+1 := by
  classical
  let property (j : Nat) := 3≤j ∧ j%2=1 ∧ G.ContainsCycle j
  have existsGood : ∃ j,property j := oddCycle
  let k := Nat.find existsGood
  have present : property k := Nat.find_spec existsGood
  obtain ⟨f,once,joined⟩ := present.2.2
  let r : Rim G k := ⟨⟨f,once⟩,joined⟩
  have hodd : k%2=1 := present.2.1
  have noThree : ¬G.ContainsCycle 3 := by
    rintro ⟨f,_,edges⟩
    have e01 := edges 0 1 (by decide)
    have e12 := edges 1 2 (by decide)
    have e20 := edges 2 0 (by decide)
    exact Bool.false_ne_true ((triangleFree _ _ _ e01 e12).symm.trans e20)
  have large : 5≤k := by
    have low : 3≤k := present.1
    by_contra! invalid
    have three : k=3 := by omega
    apply noThree
    rw [←three]
    exact exactRim G r
  have shorter : MissingShorterOdd G k := by
    intro j parity few actual
    by_cases basic : 3≤j
    · have limit := Nat.find_min' existsGood (show property j from ⟨basic,parity,actual⟩)
      omega
    have one : j=1 := by omega
    subst j
    obtain ⟨f,_,edges⟩ := actual
    exact Bool.false_ne_true ((G.loopless (f 0)).symm.trans (edges 0 0 (by decide)))
  have fits : k≤n := by simpa using Fintype.card_le_of_injective r.vertices r.vertices.injective
  have upper := physical G r hodd large shorter ((n-k)*(n-k)/4) fun H missing=>
    ActualMantelCore.edge_bound H (triangle_free_of_no_three H (missing 3 (by decide) (by omega)))
  have cut : n-k≤n-5 := by omega
  have squares := Nat.div_le_div_right (c := 4) (Nat.mul_le_mul cut cut)
  have rest : 2*n-k≤2*n-5 := by omega
  have total := upper.trans (Nat.add_le_add rest squares)
  let t := n-5
  have forward : n-1=t+4 := by dsimp [t];omega
  have backward : 2*n-5=2*t+5 := by dsimp [t];omega
  change G.edgeCount≤2*n-5+t*t/4 at total
  rw [backward] at total
  rw [forward,show (t+4)*(t+4)=t*t+4*(2*t+4) by ring]
  omega


#print axioms physical
#print axioms excludes_large_odd_girth
#print axioms triangle_free_odd_ceiling

end Erdos556External.C13OddRimBudget
