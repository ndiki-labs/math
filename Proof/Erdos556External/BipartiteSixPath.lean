module
import all Erdos556External.CompatibleForestCycle
import all Erdos556External.AcceptedDenseCore

/-! Private #556, Christian Hissibini. Necessary forest recruitment.
r85 IMPAIRS-HALL-FERMETURE-UNIFORME, "Fermer les forêts": a real bipartite
core of minimum degree four gives a six-edge path starting in either
prescribed part. The alternating cut, not an unrestricted colour graph,
is essential. This support is not an independent progress unit. -/
namespace Erdos556External.BipartiteSixPath
open Erdos556 Erdos556Splices
set_option autoImplicit false

/-- Six greedy fresh choices. Only previously used vertices in the next
part are banned, with respective budgets0,1,1,2,2,3. -/
theorem from_actual_neighbours {V : Type} (edge : V → V → Prop)
    (part : V → Bool) (host : List V) (pool : V → List V)
    (distinct : ∀ x∈host,(pool x).Nodup)
    (minimum : ∀ x∈host,4≤(pool x).length)
    (actual : ∀ x∈host,∀ y∈pool x,y∈host ∧ edge x y ∧ part y= !(part x))
    (x0 : V) (start : x0∈host) :
    ∃ vertices : List V,Simple edge vertices ∧ vertices.length=7 ∧ vertices.head?=some x0 ∧
      vertices⊆host ∧
      (∀ b,(vertices.filter (fun x => decide (part x=b))).length≤4) ∧
      ∀ (i : Nat) (hi : i<vertices.length),
        part vertices[i]=(if i%2=0 then part x0 else !(part x0)) := by
  classical
  have choose (x : V) (hx : x∈host) (banned : List V) (small : banned.length<4) :
      ∃ y,y∈host ∧ edge x y ∧ part y= !(part x) ∧ y∉banned := by
    obtain ⟨y,hy,fresh⟩ := ThreeTransitions.chooseFresh (pool x) banned (distinct x hx)
      (by have := minimum x hx;omega)
    obtain ⟨member,adjacent,flips⟩ := actual x hx y hy
    exact ⟨y,member,adjacent,flips,fresh⟩
  obtain ⟨x1,h1,e01,p1,_⟩ := choose x0 start [] (by simp)
  obtain ⟨x2,h2,e12,p2,f2⟩ := choose x1 h1 [x0] (by simp)
  obtain ⟨x3,h3,e23,p3,f3⟩ := choose x2 h2 [x1] (by simp)
  obtain ⟨x4,h4,e34,p4,f4⟩ := choose x3 h3 [x0,x2] (by simp)
  obtain ⟨x5,h5,e45,p5,f5⟩ := choose x4 h4 [x1,x3] (by simp)
  obtain ⟨x6,h6,e56,p6,f6⟩ := choose x5 h5 [x0,x2,x4] (by simp)
  have p2' : part x2=part x0 := by simpa [p1] using p2
  have p3' : part x3= !(part x0) := by simpa [p2'] using p3
  have p4' : part x4=part x0 := by simpa [p3'] using p4
  have p5' : part x5= !(part x0) := by simpa [p4'] using p5
  have p6' : part x6=part x0 := by simpa [p5'] using p6
  have apart {x y : V} (left : part x=part x0) (right : part y= !(part x0)) : x≠y := by
    intro equal
    have values := congrArg part equal
    rw [left,right] at values
    cases b : part x0 <;> simp [b] at values
  have n01 := apart rfl p1
  have n03 := apart rfl p3'
  have n05 := apart rfl p5'
  have n21 := apart p2' p1
  have n23 := apart p2' p3'
  have n25 := apart p2' p5'
  have n41 := apart p4' p1
  have n43 := apart p4' p3'
  have n45 := apart p4' p5'
  have n61 := apart p6' p1
  have n63 := apart p6' p3'
  have n65 := apart p6' p5'
  have n20 : x2≠x0 := by simpa using f2
  have n31 : x3≠x1 := by simpa using f3
  have fresh4 : x4≠x0 ∧ x4≠x2 := by simpa using f4
  have fresh5 : x5≠x1 ∧ x5≠x3 := by simpa using f5
  have fresh6 : x6≠x0 ∧ x6≠x2 ∧ x6≠x4 := by simpa using f6
  have n40 := fresh4.1
  have n42 := fresh4.2
  have n51 := fresh5.1
  have n53 := fresh5.2
  have n60 := fresh6.1
  have n62 := fresh6.2.1
  have n64 := fresh6.2.2
  have simple : Simple edge [x0,x1,x2,x3,x4,x5,x6] := by
    refine ⟨?_,.cons e01 (.cons e12 (.cons e23 (.cons e34 (.cons e45 (.cons e56 (.single x6))))))⟩
    simp [n01,Ne.symm n20,n03,Ne.symm n40,n05,Ne.symm n60,
      Ne.symm n21,Ne.symm n31,Ne.symm n41,Ne.symm n51,Ne.symm n61,
      n23,Ne.symm n42,n25,Ne.symm n62,Ne.symm n43,Ne.symm n53,Ne.symm n63,
      n45,Ne.symm n64,Ne.symm n65]
  refine ⟨[x0,x1,x2,x3,x4,x5,x6],simple,rfl,rfl,?_,?_,?_⟩
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro b
    cases h0 : part x0 <;> cases b <;> simp [p1,p2',p3',p4',p5',p6',h0]
  · intro i hi
    have bounds : i<7 := by simpa using hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [p1,p2',p3',p4',p5',p6']

/-- The accepted degree peeling recruits the core itself. The chosen
start is in the requested part of that actual core; the six-edge path
retains support, alternation and the exact per-part removal budget. -/
theorem from_edge_surplus {N : Nat} (G : RamseyC9.Graph N)
    (part : Fin N → Bool) (bipartite : ∀ x y,G.Adj x y → part x≠part y)
    (host : List (Fin N)) (distinct : host.Nodup)
    (surplus : RamseyC9.deletionBudget 3 host.length<G.edgeCountIn host)
    (preferred : Bool) :
    ∃ (vertices : List (Fin N)) (start : Fin N),
      Simple G.Adj vertices ∧ vertices.length=7 ∧ vertices.head?=some start ∧
      part start=preferred ∧ vertices⊆host ∧
      (∀ b,(vertices.filter (fun x => decide (part x=b))).length≤4) ∧
      ∀ (i : Nat) (hi : i<vertices.length),
        part vertices[i]=(if i%2=0 then preferred else !preferred) := by
  classical
  obtain ⟨core,cd,cs,many,degree⟩ := AcceptedDenseCore.core_from_edge_surplus G 3 host distinct surplus
  let pool := fun x => core.filter (fun y => decide (G.Adj x y))
  have poolDistinct : ∀ x∈core,(pool x).Nodup := fun _ _ => cd.filter _
  have poolMinimum : ∀ x∈core,4≤(pool x).length := by
    intro x hx
    have d := degree x hx
    have value : 3<(pool x).length := by
      simpa [pool,RamseyC9.Graph.degreeIn,List.countP_eq_length_filter] using d
    omega
  have poolActual : ∀ x∈core,∀ y∈pool x,y∈core ∧ G.Adj x y ∧ part y= !(part x) := by
    intro x _ y hy
    have member := List.mem_filter.mp hy
    have adjacent : G.Adj x y := of_decide_eq_true member.2
    have different := bipartite x y adjacent
    refine ⟨member.1,adjacent,?_⟩
    cases hx : part x <;> cases hy : part y <;> simp_all
  let x := core[0]'(by omega)
  have xIn : x∈core := List.getElem_mem _
  have startExists : ∃ start∈core,part start=preferred := by
    by_cases correct : part x=preferred
    · exact ⟨x,xIn,correct⟩
    · obtain ⟨y,hy,_⟩ := ThreeTransitions.chooseFresh (pool x) [] (poolDistinct x xIn)
        (by have := poolMinimum x xIn;simp;omega)
      have data := poolActual x xIn y hy
      refine ⟨y,data.1,?_⟩
      rw [data.2.2]
      cases hx : part x <;> cases preferred <;> simp_all
  obtain ⟨start,startIn,correct⟩ := startExists
  obtain ⟨vertices,simple,size,first,inside,loss,alternates⟩ := from_actual_neighbours
    G.Adj part core pool poolDistinct poolMinimum poolActual start startIn
  refine ⟨vertices,start,simple,size,first,correct,fun x hx => cs (inside hx),loss,?_⟩
  intro i hi
  simpa only [correct] using alternates i hi

#print axioms Erdos556External.BipartiteSixPath.from_actual_neighbours
#print axioms Erdos556External.BipartiteSixPath.from_edge_surplus
end Erdos556External.BipartiteSixPath
