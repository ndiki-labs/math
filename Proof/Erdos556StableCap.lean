module
import all Erdos556.CommonNeighbourPools
import all Erdos556.DistinctRepresentatives
import all Erdos556.IndexedPaths
import all Erdos556.OddReturn
import all Erdos556External.AbsentSeedStructure
import all Erdos556External.ActualFullClasses
import all Erdos556External.ActualTailMissingSeed
import all Erdos556External.BridgeOrders
import all Erdos556External.CliqueInsertion
import all Erdos556External.CompatibleForestCycle
import all Erdos556External.ConsecutiveCycleUpper
import all Erdos556External.CutStarCleaning
import all Erdos556External.EvenPrefixForest
import all Erdos556External.NucleusRecruitment
import all Erdos556External.PathCyclePrimitives
import all Erdos556External.TailJGeometry
import all Erdos556External.UniformAlternating
import Mathlib.Data.List.FinRange
import all Erdos556External.CliqueKernelClosure
import all Erdos556External.OddTwoColourStability

section Source_Erdos556External_ActualOddStableCap

/-! Private #556, Christian Hissibini. CANDIDATE, not yet admitted.
Large-order stable-set bound needed by the uniform J return. Apply the
proved two-colour stability result to the actual red-independent list.
Keep the resulting complete cut, without reinserting the omitted vertex,
then consume the actual two-clique contradiction. Domain m>=10.
This does not prove the initial hereditary blue departure or the master.
-/
namespace Erdos556External.ActualOddStableCap
open Erdos556
set_option autoImplicit false

theorem cycle_from_stable_list {N m : Nat} (ten : 10≤m) (many : 8*m+1≤N)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (host : List (Fin N)) (distinct : host.Nodup) (size : host.length=4*m-3)
    (noRed : ∀ x∈host,∀ y∈host,x≠y → colour x y≠red) : MonochromaticCycle (2*m+1) colour := by
  classical
  apply Classical.byContradiction
  intro cycleFree
  have palette : ∀ x∈host,∀ y∈host,x≠y → colour x y=green ∨ colour x y=blue := by
    intro x hx y hy different
    exact (CliqueKernelClosure.colour_palette red green blue (colour x y) rg rb gb).resolve_left (noRed x hx y hy different)
  have closePartition (c d : Fin 3) (rc : red≠c) (rd : red≠d) (cd : c≠d)
      (P : OddTwoColourStability.Partition m colour c d host) : MonochromaticCycle (2*m+1) colour := by
    have coreND := (List.nodup_append.mp P.distinct).1
    have data := List.nodup_append.mp coreND
    have order := P.order
    have omitted := P.fewOmitted
    have leftUpper := P.leftUpper
    have rightUpper := P.rightUpper
    have leftLower : 2*m-4≤P.left.length := by omega
    have rightLower : 2*m-4≤P.right.length := by omega
    exact CliqueKernelClosure.cycle_of_actual_two_cliques ten many colour symmetric red d c rd rc cd.symm
      P.left P.right data.1 data.2.1 data.2.2 leftLower leftUpper rightLower rightUpper
      P.leftClique P.rightClique P.cut
  rcases OddTwoColourStability.recruit (by omega : 6≤m) colour symmetric green blue gb host distinct
      (by omega) palette cycleFree with first|second
  · obtain ⟨P⟩ := first
    exact cycleFree (closePartition green blue rg rb gb P)
  · obtain ⟨P⟩ := second
    exact cycleFree (closePartition blue green rb rg gb.symm P)

/-- Exact list-shaped cap required by the J consumer, under the absence
of the target cycle. No stability theorem, partition or kernel exclusion
is supplied as a premise. -/
theorem stable_cap {N m : Nat} (ten : 10≤m) (many : 8*m+1≤N)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∀ xs : List (Fin N),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠red) → xs.length≤4*m-4 := by
  intro xs distinct noRed
  by_cases bound : xs.length≤4*m-4
  · exact bound
  · have room : 4*m-3≤xs.length := by omega
    let chosen := xs.take (4*m-3)
    have chosenSize : chosen.length=4*m-3 := by simp only [chosen,List.length_take,Nat.min_eq_left room]
    have chosenInside : chosen⊆xs := fun _ hx => List.mem_of_mem_take hx
    exact False.elim (cycleFree (cycle_from_stable_list ten many colour symmetric red green blue rg rb gb
      chosen distinct.take chosenSize (fun x hx y hy different => noRed x (chosenInside hx) y (chosenInside hy) different)))

#print axioms Erdos556External.ActualOddStableCap.stable_cap
end Erdos556External.ActualOddStableCap

end Source_Erdos556External_ActualOddStableCap

section Source_Erdos556External_NearCliqueEndpointPath

/-! Private #556, Christian Hissibini. Source r85 absent-seed branch.
Recruit an exact path with BOTH endpoints outside the FULL clique A,
from an actual Q with at most one missing edge per vertex into A.
This is the path producer missing from the already compiled structure.
No path, bridges, matching or endpoint opening is to be supplied. -/
namespace Erdos556External.NearCliqueEndpointPath
open Erdos556 Erdos556Splices DistinctRepresentatives
set_option autoImplicit false

theorem list_of_indexed_path {V : Type} {edge : V → V → Prop} {n : Nat}
    (p : OddWindows.Path edge n) : Simple edge (List.ofFn p.vertex) := by
  refine ⟨List.nodup_ofFn.mpr p.injective,?_⟩
  apply CompatibleForestCycle.chain_of_steps
  intro i hi
  have bound : i+1<n := by simpa using hi
  simpa only [List.getElem_ofFn] using p.step ⟨i,by omega⟩

theorem clique_chain {V : Type} (edge : V → V → Prop) (A vertices : List V)
    (clique : ∀ x∈A,∀ y∈A,x≠y → edge x y)
    (distinct : vertices.Nodup) (inside : vertices⊆A) : Chain edge vertices := by
  apply CompatibleForestCycle.chain_of_steps
  intro i hi
  apply clique _ (inside (List.getElem_mem _)) _ (inside (List.getElem_mem _))
  intro equal
  have same : i=i+1 := distinct.eq_of_getElem_eq (by omega) hi equal
  omega

theorem source_orders {a q n : Nat} (three : 3≤n) (two : 2≤q) (total : n+2≤a+q) (twice : n+4≤2*a) :
    let k := max 2 (n+2-a)
    2≤k ∧ k≤q ∧ 2*k-1≤n ∧ k+1≤a ∧ n-(2*k-1)+k≤a-1 := by
  dsimp only
  omega

/-- Actual alternating base path with two distinct Q endpoints and
all bridge vertices in A. The finite representative theorem selects
the bridges from the actual two-endpoint common-neighbour pools. -/
theorem alternating_base {N k : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (A Q : List (Fin N)) (aDistinct : A.Nodup) (qDistinct : Q.Nodup)
    (apart : ∀ x∈Q,∀ a∈A,x≠a) (two : 2≤k) (qStock : k≤Q.length) (aStock : k+1≤A.length)
    (missing : ∀ x∈Q,(A.filter (fun a => decide (colour x a≠c))).length≤1) :
    ∃ (chain : OddReturn.ReservedChain (fun x y => colour x y=c) k),
      (∀ i,chain.witness i∈Q) ∧ (∀ i,chain.anchor i∈A) := by
  classical
  let q := fun i : Fin k => Q[i.val]'(by have := i.isLt;omega)
  have qIn : ∀ i,q i∈Q := fun i => List.getElem_mem _
  have qInjective : Function.Injective q := by
    intro i j equal
    exact Fin.ext (qDistinct.eq_of_getElem_eq (by have := i.isLt;omega) (by have := j.isLt;omega) equal)
  let bad := fun x => A.filter (fun a => decide (colour x a≠c))
  let choices := fun i : Fin (k-1) => available A
    (bad (q ⟨i.val,by omega⟩)++bad (q ⟨i.val+1,by omega⟩))
  have choiceDistinct : ∀ i,(choices i).Nodup := fun _ => aDistinct.filter _
  have enough : ∀ i,k-1≤(choices i).length := by
    intro i
    have budget := available_budget A
      (bad (q ⟨i.val,by omega⟩)++bad (q ⟨i.val+1,by omega⟩)) aDistinct
    change A.length≤(choices i).length+_ at budget
    simp only [List.length_append] at budget
    have lb := missing _ (qIn ⟨i.val,by omega⟩)
    have rb := missing _ (qIn ⟨i.val+1,by omega⟩)
    change (bad (q ⟨i.val,by omega⟩)).length≤1 at lb
    change (bad (q ⟨i.val+1,by omega⟩)).length≤1 at rb
    omega
  obtain ⟨bridge,bi,bm⟩ := select (k-1) choices choiceDistinct enough
  have bIn : ∀ i,bridge i∈A := fun i => ((mem_available _ _ _).mp (bm i)).1
  have edges : ∀ i,colour (q ⟨i.val,by omega⟩) (bridge i)=c ∧
      colour (q ⟨i.val+1,by omega⟩) (bridge i)=c := by
    intro i
    have away := ((mem_available _ _ _).mp (bm i)).2
    have good (x : Fin N) (noBad : bridge i∉bad x) : colour x (bridge i)=c := by
      apply Classical.byContradiction
      intro absent
      exact noBad (List.mem_filter.mpr ⟨bIn i,by simpa using absent⟩)
    exact ⟨good _ (fun no => away (List.mem_append_left _ no)),
      good _ (fun no => away (List.mem_append_right _ no))⟩
  let chain : OddReturn.ReservedChain (fun x y => colour x y=c) k := {
    witness := q
    anchor := bridge
    witnessesDistinct := qInjective
    anchorsDistinct := bi
    disjoint := fun i j => apart (q i) (qIn i) (bridge j) (bIn j)
    enter := fun i => (edges i).1
    leave := fun i => (symmetric _ _).trans (edges i).2 }
  exact ⟨chain,qIn,bIn⟩

theorem base_support {N k : Nat} {colour : EdgeColouring N} {c : Fin 3}
    (chain : OddReturn.ReservedChain (fun x y => colour x y=c) k)
    (A Q : List (Fin N)) (qIn : ∀ i,chain.witness i∈Q) (aIn : ∀ i,chain.anchor i∈A) :
    List.ofFn chain.path.vertex ⊆ A++Q := by
  intro x hx
  obtain ⟨i,equal⟩ := List.mem_ofFn.mp hx
  rw [←equal]
  change OddReturn.alternatingVertex chain.witness chain.anchor i∈A++Q
  unfold OddReturn.alternatingVertex
  split
  · exact List.mem_append_right _ (qIn _)
  · exact List.mem_append_left _ (aIn _)

theorem base_endpoints {N k : Nat} {colour : EdgeColouring N} {c : Fin 3}
    (chain : OddReturn.ReservedChain (fun x y => colour x y=c) k) (two : 2≤k) :
    (List.ofFn chain.path.vertex).head?=some (chain.witness ⟨0,by omega⟩) ∧
      (List.ofFn chain.path.vertex).getLast?=some (chain.witness ⟨k-1,by omega⟩) ∧
      (List.ofFn chain.path.vertex)[1]'(by simp;omega)=chain.anchor ⟨0,by omega⟩ := by
  have firstPos : 0<(List.ofFn chain.path.vertex).length := by simp;omega
  have lastPos : (List.ofFn chain.path.vertex).length-1<(List.ofFn chain.path.vertex).length := by simp;omega
  refine ⟨?_,?_,?_⟩
  · rw [List.head?_eq_getElem?,List.getElem?_eq_getElem firstPos,List.getElem_ofFn]
    exact congrArg some (chain.first (by omega))
  · rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem lastPos,List.getElem_ofFn]
    have index : (⟨(List.ofFn chain.path.vertex).length-1,by simpa using lastPos⟩ : Fin (2*k-1))=
        ⟨2*k-2,by omega⟩ := Fin.ext (by simp;omega)
    rw [index]
    exact congrArg some (chain.last (by omega))
  · rw [List.getElem_ofFn]
    simp [OddReturn.ReservedChain.path,OddReturn.alternatingVertex]

theorem extend_base {N k R : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (A Q : List (Fin N)) (aDistinct : A.Nodup)
    (apart : ∀ x∈Q,∀ a∈A,x≠a)
    (clique : ∀ a∈A,∀ b∈A,a≠b → colour a b=c)
    (chain : OddReturn.ReservedChain (fun x y => colour x y=c) k)
    (qIn : ∀ i,chain.witness i∈Q) (aIn : ∀ i,chain.anchor i∈A) (two : 2≤k)
    (missing : ∀ x∈Q,(A.filter (fun a => decide (colour x a≠c))).length≤1)
    (stock : R+k≤A.length-1) :
    ∃ vertices : List (Fin N),Simple (fun x y => colour x y=c) vertices ∧
      vertices.length=(2*k-1)+R ∧
      vertices.head?=some (chain.witness ⟨0,by omega⟩) ∧
      vertices.getLast?=some (chain.witness ⟨k-1,by omega⟩) ∧ vertices⊆A++Q := by
  classical
  let base := List.ofFn chain.path.vertex
  have baseSimple := list_of_indexed_path chain.path
  have baseSize : base.length=2*k-1 := by simp [base]
  have baseInside := base_support chain A Q qIn aIn
  obtain ⟨baseFirst,baseLast,baseSecond⟩ := base_endpoints chain two
  let q0 := chain.witness (⟨0,by omega⟩ : Fin k)
  let qLast := chain.witness (⟨k-1,by omega⟩ : Fin k)
  let a0 := chain.anchor (⟨0,by omega⟩ : Fin (k-1))
  by_cases zero : R=0
  · subst R
    exact ⟨base,baseSimple,by simpa using baseSize,baseFirst,baseLast,baseInside⟩
  let bridges := List.ofFn chain.anchor
  let bad := A.filter (fun a => decide (colour q0 a≠c))
  let free := available A (bridges++bad)
  have badBound : bad.length≤1 := missing q0 (qIn _)
  have budget := available_budget A (bridges++bad) aDistinct
  change A.length≤free.length+(bridges++bad).length at budget
  have bridgeCount : bridges.length=k-1 := by simp [bridges]
  have freeMany : R≤free.length := by simp only [List.length_append] at budget;omega
  let extras := free.take R
  have extraCount : extras.length=R := by simp [extras];omega
  have extraDistinct : extras.Nodup := (List.take_sublist _ _).nodup (aDistinct.filter _)
  have extraData : ∀ x∈extras,x∈A ∧ x∉bridges ∧ colour q0 x=c := by
    intro x hx
    obtain ⟨inside,away⟩ := (mem_available x A (bridges++bad)).mp (List.mem_of_mem_take hx)
    have noBridges : x∉bridges := fun member => away (List.mem_append_left _ member)
    have good : colour q0 x=c := by
      apply Classical.byContradiction
      intro missing
      exact away (List.mem_append_right _ (List.mem_filter.mpr ⟨inside,by simpa using missing⟩))
    exact ⟨inside,noBridges,good⟩
  have fresh : Disjoint extras base := by
    intro x hx y hy
    obtain ⟨i,equal⟩ := List.mem_ofFn.mp hy
    rw [←equal]
    change x≠OddReturn.alternatingVertex chain.witness chain.anchor i
    unfold OddReturn.alternatingVertex
    split
    · exact Ne.symm (apart _ (qIn _) x (extraData x hx).1)
    · intro equal
      apply (extraData x hx).2.1
      exact List.mem_ofFn.mpr ⟨_,equal.symm⟩
  have shape : ∃ rest,base=q0::a0::rest := by
    obtain ⟨tail,tailShape⟩ := List.head?_eq_some_iff.mp baseFirst
    cases tail with
    | nil => simp [base,tailShape] at baseSize;omega
    | cons a rest =>
      have equal : a=a0 := by simpa only [base,tailShape,List.getElem_cons_succ,List.getElem_cons_zero] using baseSecond
      exact ⟨rest,by simpa only [equal] using tailShape⟩
  obtain ⟨rest,shape⟩ := shape
  have suffixSimple : Simple (fun x y => colour x y=c) (a0::rest) := by
    have simple : Simple (fun x y => colour x y=c) (q0::a0::rest) := by simpa only [←shape] using baseSimple
    refine ⟨simple.1.tail,?_⟩
    cases simple.2 with | cons _ tail => exact tail
  have suffixLast : (a0::rest).getLast?=some qLast := by
    change base.getLast?=some qLast at baseLast
    simpa only [shape,List.getLast?_cons_cons] using baseLast
  have extraNE : extras≠[] := by intro empty;simp only [empty,List.length_nil] at extraCount;omega
  let enter := extras.head extraNE
  let exit := extras.getLast extraNE
  have enterIn : enter∈extras := List.head_mem extraNE
  have exitIn : exit∈extras := List.getLast_mem extraNE
  have extraSimple : Simple (fun x y => colour x y=c) extras :=
    ⟨extraDistinct,clique_chain _ A extras clique extraDistinct (fun x hx => (extraData x hx).1)⟩
  have exitDifferent : exit≠a0 := by
    intro equal
    apply (extraData exit exitIn).2.1
    exact List.mem_ofFn.mpr ⟨⟨0,by omega⟩,equal.symm⟩
  have into : colour q0 enter=c := (extraData enter enterIn).2.2
  have out : colour exit a0=c := clique exit (extraData exit exitIn).1 a0 (aIn _) exitDifferent
  have originalND : ([q0]++[]++(a0::rest)).Nodup := by simpa only [List.append_nil,List.singleton_append,←shape] using baseSimple.1
  have leftFresh : Disjoint [q0] extras := by
    intro x hx y hy
    have equal : x=q0 := by simpa using hx
    subst x
    exact Ne.symm (fresh y hy q0 (by simp [shape]))
  have rightFresh : Disjoint extras (a0::rest) := by
    intro x hx y hy
    exact fresh x hx y (by rw [shape];exact List.mem_cons_of_mem q0 hy)
  obtain ⟨simple,first,last,_⟩ := splice [q0] [] (a0::rest) extras q0 qLast q0 enter exit a0 R
    originalND ⟨by simp,.single q0⟩ suffixSimple extraSimple rfl suffixLast rfl rfl
    (List.head?_eq_some_head extraNE) (List.getLast?_eq_some_getLast extraNE)
    into out leftFresh rightFresh (by simpa using extraCount)
  refine ⟨[q0]++extras++(a0::rest),simple,?_,first,last,?_⟩
  · have count : (q0::a0::rest).length=2*k-1 := by simpa only [←shape] using baseSize
    simp only [List.length_append,List.length_cons,List.length_nil] at count ⊢
    omega
  · intro x hx
    rcases List.mem_append.mp hx with before|suffix
    · rcases List.mem_append.mp before with firstMem|extraMem
      · have equal : x=q0 := by simpa using firstMem
        rw [equal]
        exact List.mem_append_right _ (qIn _)
      · exact List.mem_append_left _ (extraData x extraMem).1
    · exact baseInside (by change x∈base;rw [shape];exact List.mem_cons_of_mem q0 suffix)

#print axioms Erdos556External.NearCliqueEndpointPath.alternating_base
#print axioms Erdos556External.NearCliqueEndpointPath.extend_base

/-- Exact n-VERTEX path with both endpoints in the actual outside
class Q. The clique completion preserves the endpoints selected by
the base; no arbitrary-endpoint opening theorem is assumed. -/
theorem recruit {N n : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (A Q : List (Fin N)) (aDistinct : A.Nodup) (qDistinct : Q.Nodup)
    (apart : ∀ x∈Q,∀ a∈A,x≠a)
    (clique : ∀ a∈A,∀ b∈A,a≠b → colour a b=c)
    (missing : ∀ x∈Q,(A.filter (fun a => decide (colour x a≠c))).length≤1)
    (three : 3≤n) (two : 2≤Q.length) (total : n+2≤A.length+Q.length) (twice : n+4≤2*A.length) :
    ∃ p : OddWindows.Path (fun x y => colour x y=c) n,
      p.vertex ⟨0,by omega⟩∈Q ∧ p.vertex ⟨n-1,by omega⟩∈Q ∧
      ∀ i,p.vertex i∈A++Q := by
  let k := max 2 (n+2-A.length)
  have orders := source_orders three two total twice
  change 2≤k ∧ k≤Q.length ∧ 2*k-1≤n ∧ k+1≤A.length ∧ n-(2*k-1)+k≤A.length-1 at orders
  obtain ⟨chain,qIn,aIn⟩ := alternating_base colour symmetric c A Q aDistinct qDistinct apart
    orders.1 orders.2.1 orders.2.2.2.1 missing
  let R := n-(2*k-1)
  obtain ⟨vertices,simple,size,first,last,inside⟩ := extend_base colour symmetric c A Q aDistinct apart clique
    chain qIn aIn orders.1 missing orders.2.2.2.2
  have length : vertices.length=n := by omega
  let p := IndexedPaths.ofList vertices simple length
  have atFirst : p.vertex ⟨0,by omega⟩=chain.witness ⟨0,by omega⟩ :=
    IndexedPaths.ofList_first vertices simple length (by omega) _ first
  have atLast : p.vertex ⟨n-1,by omega⟩=chain.witness ⟨k-1,by omega⟩ :=
    IndexedPaths.ofList_last vertices simple length (by omega) _ last
  refine ⟨p,by rw [atFirst];exact qIn _,by rw [atLast];exact qIn _,?_⟩
  intro i
  exact inside (List.getElem_mem _)

#print axioms Erdos556External.NearCliqueEndpointPath.recruit
end Erdos556External.NearCliqueEndpointPath

end Source_Erdos556External_NearCliqueEndpointPath

section Source_Erdos556External_AbsentSeedPath

/-! Private #556, Christian Hissibini. Source r85 absent-seed branch:
produce the exact path, with BOTH endpoints outside full A, from the
actual two-clique partition. Its clique cap and stock inequalities are
explicit here and must be derived from actual J in the strong caller. -/
namespace Erdos556External.AbsentSeedPath
open Erdos556 Erdos556Splices AbsentSeedStructure
set_option autoImplicit false

theorem recruit {N n cap : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (missingColour wanted : Fin 3)
    (A host : List (Fin N)) (aDistinct : A.Nodup) (hostDistinct : host.Nodup)
    (inside : A⊆host)
    (palette : ∀ x∈host,∀ y∈host,x≠y → colour x y=missingColour ∨ colour x y=wanted)
    (absent : ¬Seed colour missingColour A host)
    (cliqueCap : ∀ xs : List (Fin N),xs.Nodup → xs⊆host →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y=wanted) → xs.length≤cap)
    (three : 3≤n) (pathRoom : n≤host.length-cap-1)
    (totalRoom : n+2≤host.length-cap) (twice : n+4≤2*A.length) :
    ∃ p : OddWindows.Path (fun x y => colour x y=wanted) n,
      (∀ i,p.vertex i∈host) ∧ p.vertex ⟨0,by omega⟩∉A ∧ p.vertex ⟨n-1,by omega⟩∉A := by
  classical
  obtain ⟨aClique,pClique,qMissing,budget⟩ := from_absent_seed colour symmetric missingColour wanted A host
    aDistinct hostDistinct inside palette absent
  have pDistinct : (P colour missingColour A host).Nodup := hostDistinct.filter _
  have qDistinct : (Q colour missingColour A host).Nodup := hostDistinct.filter _
  have pInside : P colour missingColour A host⊆host := fun x hx => ((mem_P colour missingColour A host x).mp hx).1
  have qInside : Q colour missingColour A host⊆host := fun x hx => ((mem_Q colour missingColour A host x).mp hx).1
  have aCap := cliqueCap A aDistinct inside aClique
  have pCap := cliqueCap (P colour missingColour A host) pDistinct pInside pClique
  by_cases small : (Q colour missingColour A host).length≤1
  · have many : n≤(P colour missingColour A host).length := by omega
    let vertices := (P colour missingColour A host).take n
    have size : vertices.length=n := by simp [vertices];omega
    have nd : vertices.Nodup := (List.take_sublist _ _).nodup pDistinct
    have inP : vertices⊆P colour missingColour A host := fun _ hx => List.mem_of_mem_take hx
    have simple : Simple (fun x y => colour x y=wanted) vertices :=
      ⟨nd,NearCliqueEndpointPath.clique_chain _ _ vertices pClique nd inP⟩
    let p := IndexedPaths.ofList vertices simple size
    have members : ∀ i,p.vertex i∈P colour missingColour A host := fun i => inP (List.getElem_mem _)
    exact ⟨p,fun i => pInside (members i),
      ((mem_P colour missingColour A host _).mp (members ⟨0,by omega⟩)).2.1,
      ((mem_P colour missingColour A host _).mp (members ⟨n-1,by omega⟩)).2.1⟩
  · have two : 2≤(Q colour missingColour A host).length := by omega
    have total : n+2≤A.length+(Q colour missingColour A host).length := by omega
    have apart : ∀ x∈Q colour missingColour A host,∀ a∈A,x≠a := by
      intro x hx a ha equal
      exact ((mem_Q colour missingColour A host x).mp hx).2.1 (equal.symm ▸ ha)
    obtain ⟨p,first,last,members⟩ := NearCliqueEndpointPath.recruit colour symmetric wanted A
      (Q colour missingColour A host) aDistinct qDistinct apart aClique qMissing three two total twice
    refine ⟨p,?_,((mem_Q colour missingColour A host _).mp first).2.1,
      ((mem_Q colour missingColour A host _).mp last).2.1⟩
    intro i
    rcases List.mem_append.mp (members i) with inA|inQ
    · exact inside inA
    · exact qInside inQ

#print axioms Erdos556External.AbsentSeedPath.recruit
end Erdos556External.AbsentSeedPath

end Source_Erdos556External_AbsentSeedPath

section Source_Erdos556External_ActualAbsentSeedPath

/-! Private #556, Christian Hissibini. r85 absent-seed path on the
actual cleaned side/J. The clique bound is DERIVED from the proved
actual-J obstruction. The full class A, not a selected subfamily,
determines the two endpoint contact bounds. -/
namespace Erdos556External.ActualAbsentSeedPath
open Erdos556 DominantBudgetRecruitment ActualTailReturnFactory ActualTailFirstWindow
open ActualTailFourWindows ActualFullClasses TailRedGreenWindows FanPathReturns ReserveWindow798
set_option autoImplicit false

def cap (m : Nat) := (9*m+4)/5

theorem profile {m : Nat} (tail : 1499≤m) (margin : 3*m≤5*marginOrder m+5) :
    3≤gap m+5 ∧ gap m+9≤L m-cap m-1 ∧ gap m+11≤L m-cap m ∧ gap m+13≤2*marginOrder m := by
  unfold gap witnessOrder L cap
  omega

theorem from_full_class {N m n : Nat} (tail : 1499≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : Factory frame) (first : FirstWindowData F) (four : FourWindowData first)
    (sizes : ∀ side,72*m<25*(frame.clean side).length+50)
    (many : CoreBudgetTail.cutoff m+2≤frame.order)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (side : Bool) (missingColour wanted : Fin 3) (contactCap : Nat)
    (choice : wanted=red ∨ wanted=green)
    (palette : ∀ x∈frame.clean side,∀ y∈frame.clean side,x≠y →
      colour x y=missingColour ∨ colour x y=wanted)
    (absent : ¬AbsentSeedStructure.Seed colour missingColour
      (lowContacts colour wanted F.W contactCap (frame.clean side)) (frame.clean side))
    (classStock : marginOrder m≤(lowContacts colour wanted F.W contactCap (frame.clean side)).length)
    (three : 3≤n) (order : n≤gap m+9) :
    ∃ p : OddWindows.Path (fun x y => colour x y=wanted) n,
      (∀ i,p.vertex i∈frame.clean side) ∧
      contactCap+1≤(contacts colour wanted F.W (p.vertex ⟨0,by omega⟩)).length ∧
      contactCap+1≤(contacts colour wanted F.W (p.vertex ⟨n-1,by omega⟩)).length := by
  classical
  let A := lowContacts colour wanted F.W contactCap (frame.clean side)
  have aDistinct : A.Nodup := (frame.eachDistinct side).filter _
  have inside : A⊆frame.clean side := fun x hx =>
    ((mem_lowContacts colour wanted F.W contactCap (frame.clean side) x).mp hx).1
  have cliqueCap : ∀ xs : List (Fin N),xs.Nodup → xs⊆frame.clean side →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y=wanted) → xs.length≤cap m := by
    intro xs nd subset clique
    have bound := TailJGeometry.clique_bound_from_actual_cleaned_J tail sides exterior colour symmetric
      red green blue different frame sizes many cycleFree side xs wanted choice nd subset clique
    change xs.length<(9*m+4)/5+1 at bound
    unfold cap
    omega
  have lower : L m≤(frame.clean side).length := by have s := sizes side;unfold L;omega
  have numerical := profile tail four.marginLower
  have aStock : marginOrder m≤A.length := classStock
  obtain ⟨p,insidePath,firstOut,lastOut⟩ := AbsentSeedPath.recruit colour symmetric missingColour wanted A
    (frame.clean side) aDistinct (frame.eachDistinct side) inside palette absent cliqueCap three
    (by omega) (by omega) (by omega)
  exact ⟨p,insidePath,
    outside_full_class colour wanted F.W contactCap (frame.clean side) _ (insidePath _) firstOut,
    outside_full_class colour wanted F.W contactCap (frame.clean side) _ (insidePath _) lastOut⟩

#print axioms Erdos556External.ActualAbsentSeedPath.from_full_class
end Erdos556External.ActualAbsentSeedPath

end Source_Erdos556External_ActualAbsentSeedPath

section Source_Erdos556External_ActualAbsentSeedReturn

/-! Private #556, Christian Hissibini. Source r85 absent-seed returns.
Recruit the path on the actual cleaned side and all return anchors in
the opposite side. There is no local path/reserve loss and no supplied
matching. Both endpoints are outside the FULL class of the absent seed.
The weighted red return must retain its four actual B anchors. -/
namespace Erdos556External.ActualAbsentSeedReturn
open Erdos556 DominantBudgetRecruitment ActualTailReturnFactory ActualTailFirstWindow
open ActualTailFourWindows ActualFullClasses TailRedGreenWindows FanPathReturns ReserveWindow798
set_option autoImplicit false

theorem reserve_sizes {m : Nat} (tail : 1499≤m) (margin : 3*m≤5*marginOrder m+5) :
    witnessOrder m-5≤TailVariableWindows.f1 m (L m) ∧
      witnessOrder m-3≤TailVariableWindows.u1 m (L m) := by
  have fl : marginOrder m≤TailVariableWindows.f1 m (L m) := Nat.min_le_left _ _
  have ul : marginOrder m≤TailVariableWindows.u1 m (L m) := Nat.min_le_right _ _
  unfold witnessOrder
  omega

theorem outside_W {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {sides : Bool → List (Fin N)} {exterior : List (Fin N)}
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m)) (F : Factory frame) :
    ∀ side,∀ x∈frame.clean side,∀ j,x≠F.W j := by
  intro side x hx j
  obtain ⟨a,equal⟩ := F.inJ j
  rw [equal]
  apply frame.outside x
  cases side <;> simp [BipartiteLayerTransport.pool,hx]

theorem internal_palette {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {sides : Bool → List (Fin N)} {exterior : List (Fin N)}
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : Factory frame) (first : FirstWindowData F) :
    ∀ side,∀ x∈frame.clean side,∀ y∈frame.clean side,x≠y →
      colour x y=first.other ∨ colour x y=F.chosen := by
  intro side x hx y hy ne
  have colours := frame.internalPalette side x hx y hy ne
  rcases first.choice with ⟨chosen,other⟩|⟨chosen,other⟩
  · simpa [chosen,other] using colours.symm
  · simpa [chosen,other] using colours

theorem green_cycle_from_no_red_seed {N m : Nat} (tail : 1499≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : Factory frame) (first : FirstWindowData F) (four : FourWindowData first)
    (sizes : ∀ side,72*m<25*(frame.clean side).length+50)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (absent : ¬AbsentSeedStructure.Seed colour first.other
      (lowContacts colour F.chosen F.W 3 (frame.clean false)) (frame.clean false)) :
    MonochromaticCycle (2*m+1) colour := by
  have choice : F.chosen=red ∨ F.chosen=green := by
    rcases first.choice with ⟨chosen,_⟩|⟨chosen,_⟩
    · exact Or.inl chosen
    · exact Or.inr chosen
  obtain ⟨stocks,_,_,_⟩ := ActualFullClasses.from_four_windows tail colour red green blue sides exterior frame F first four
  have numerical := ActualAbsentSeedPath.profile tail four.marginLower
  obtain ⟨p,inside,left,right⟩ := ActualAbsentSeedPath.from_full_class (n:=gap m+9) tail colour symmetric red green blue
    different sides exterior frame F first four sizes frame.many cycleFree false first.other F.chosen 3 choice
    (internal_palette frame F first false) absent (stocks false).2 (by omega) (Nat.le_refl _)
  have enough := (reserve_sizes tail four.marginLower).1
  have gBig : 9≤witnessOrder m := by unfold witnessOrder;omega
  let A := fun i : Fin ((witnessOrder m-6)+1) =>
    four.late.redFamily true ⟨i.val,by have := i.isLt;omega⟩
  have ai : Function.Injective A := by
    intro i j equal
    have values := congrArg (fun k : Fin (TailVariableWindows.f1 m (L m)) => k.val)
      ((four.late.redInjective true) equal)
    exact Fin.ext values
  have aIn : ∀ i,A i∈frame.clean true := fun i => four.late.redInside true _
  have wa : ∀ i j,F.W i≠A j := fun i j => Ne.symm (outside_W frame F true _ (aIn j) i)
  have pw : ∀ i j,p.vertex i≠F.W j := fun i j => outside_W frame F false _ (inside i) j
  have pa : ∀ i j,p.vertex i≠A j := fun i j =>
    (List.nodup_append.mp frame.distinct).2.2 _ (inside i) _ (aIn j)
  have aBad : ∀ i,(missing colour F.chosen F.W (A i)).length≤2 := fun i => four.late.greenDefects true _
  have right' : 4≤(contacts colour F.chosen F.W (p.vertex ⟨gap m+8,by omega⟩)).length := by
    have index : (⟨gap m+8,by omega⟩ : Fin (gap m+9))=⟨(gap m+9)-1,by omega⟩ :=
      Fin.ext (by change gap m+8=(gap m+9)-1;omega)
    rw [index]
    exact right
  have length : gap m+2*witnessOrder m=2*m+1 := by unfold gap witnessOrder;omega
  exact cycle_from_fan_bounds (D:=gap m+8) (t:=witnessOrder m-6) (h:=2)
    colour symmetric F.chosen p F.W A F.injective ai wa pw pa aBad left right' (by omega) (by omega)

#print axioms Erdos556External.ActualAbsentSeedReturn.green_cycle_from_no_red_seed

theorem red_cycle_from_no_green_seed {N m : Nat} (tail : 1499≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : Factory frame) (first : FirstWindowData F) (four : FourWindowData first)
    (sizes : ∀ side,72*m<25*(frame.clean side).length+50)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (absent : ¬AbsentSeedStructure.Seed colour F.chosen
      (lowContacts colour first.other F.W 2 (frame.clean false)) (frame.clean false)) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  have choice : first.other=red ∨ first.other=green := by
    rcases first.choice with ⟨_,other⟩|⟨_,other⟩
    · exact Or.inr other
    · exact Or.inl other
  obtain ⟨stocks,_,_,_⟩ := ActualFullClasses.from_four_windows tail colour red green blue sides exterior frame F first four
  have numerical := ActualAbsentSeedPath.profile tail four.marginLower
  obtain ⟨p,inside,left,right⟩ := ActualAbsentSeedPath.from_full_class (n:=gap m+5) tail colour symmetric red green blue
    different sides exterior frame F first four sizes frame.many cycleFree false F.chosen first.other 2 choice
    (fun x hx y hy ne => (internal_palette frame F first false x hx y hy ne).symm)
    absent (stocks false).1 numerical.1 (by omega)
  have enough := (reserve_sizes tail four.marginLower).2
  have gBig : 9≤witnessOrder m := by unfold witnessOrder;omega
  have fourB : 4≤TailFirstWindow.firstOrder m-gap m := by have bound := first.number;omega
  have bInside : ∀ side i,first.anchors side i∈frame.clean side :=
    fun side i => TailFirstWindow.free_subset F side (first.inside side i)
  obtain ⟨nearby,_,nearbySize,_,A,ai,aInside,aClass,special⟩ := WeightedWindowReserve.reserve_four_B
    (r:=(witnessOrder m-8)+5) false (by omega) fourB (by omega)
    frame.clean frame.distinct first.anchors four.late.greenFamily first.injective four.late.greenInjective
    bInside four.late.greenInside
  have noLocal : nearby=[] := by
    apply List.eq_nil_of_length_eq_zero
    omega
  have aIn : ∀ i,A i∈frame.clean true := by
    intro i
    rcases aInside i with opposite|localMember
    · exact opposite
    · exact False.elim (by simpa only [noLocal,List.not_mem_nil] using localMember)
  have bDefects : ∀ side i,(missing colour first.other F.W (first.anchors side i)).length≤1 := by
    intro side i
    obtain ⟨exceptional,fan⟩ := first.fans side i
    have subset : missing colour first.other F.W (first.anchors side i)⊆[exceptional] := by
      intro j hj
      have bad := (mem_missing colour first.other F.W _ j).mp hj
      have equal : j=exceptional := by
        apply Classical.byContradiction
        intro ne
        exact bad (fan j ne)
      simpa using equal
    have count := ((List.nodup_finRange (witnessOrder m)).filter
      (fun j => decide (colour (first.anchors side i) (F.W j)≠first.other))).length_le_of_subset subset
    simpa [missing] using count
  have aBad : ∀ i,(missing colour first.other F.W (A i)).length≤3 := by
    intro i
    rcases aClass i with ⟨j,equal⟩|⟨side,j,equal⟩
    · rw [equal]
      change (missing colour first.other F.W (first.anchors true j)).length≤3
      have bound := bDefects true j
      omega
    · rw [equal]
      exact four.late.redDefects side j
  have aSpecial : ∀ i,i.val≤2 ∨ i.val=(witnessOrder m-8)+4 →
      (missing colour first.other F.W (A i)).length≤1 := by
    intro i hi
    obtain ⟨j,equal⟩ := special i (by omega)
    rw [equal]
    exact bDefects true j
  have wa : ∀ i j,F.W i≠A j := fun i j => Ne.symm (outside_W frame F true _ (aIn j) i)
  have pw : ∀ i j,p.vertex i≠F.W j := fun i j => outside_W frame F false _ (inside i) j
  have pa : ∀ i j,p.vertex i≠A j := fun i j =>
    (List.nodup_append.mp frame.distinct).2.2 _ (inside i) _ (aIn j)
  have right' : 3≤(contacts colour first.other F.W (p.vertex ⟨gap m+4,by omega⟩)).length := by
    have index : (⟨gap m+4,by omega⟩ : Fin (gap m+5))=⟨(gap m+5)-1,by omega⟩ :=
      Fin.ext (by change gap m+4=(gap m+5)-1;omega)
    rw [index]
    exact right
  have length : gap m+2*witnessOrder m=2*m+1 := by unfold gap witnessOrder;omega
  exact WeightedFanReturn.cycle_from_weighted_fans (D:=gap m+4) (n:=witnessOrder m-8)
    colour symmetric first.other p F.W A F.injective ai wa pw pa aBad aSpecial left right' (by omega) (by omega)

#print axioms Erdos556External.ActualAbsentSeedReturn.red_cycle_from_no_green_seed
end Erdos556External.ActualAbsentSeedReturn

end Source_Erdos556External_ActualAbsentSeedReturn

section Source_Erdos556External_ActualTailJClosure

/-! Private #556, Christian Hissibini. Source r85 uniform-tail actual
J closure: both-seed forest or absent-seed endpoint path, exhaustively.
The initial blue paths, global stable-set cap and chosen-colour density
remain explicit in the strong consumer. This is not the universal master.
-/
namespace Erdos556External.ActualTailJClosure
open Erdos556 Erdos556External BipartiteLayerTransport DominantBudgetRecruitment
open ReserveWindow798 ActualTailReturnFactory ActualTailFirstWindow ActualTailFourWindows
open ActualBipartiteLayers SaturatedExterior ExteriorPartitionBudget ActualTailJFromSparse
set_option autoImplicit false

theorem close_cleaned_J {N m : Nat} (tail : 1499≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : Factory frame) (first : FirstWindowData F) (four : FourWindowData first)
    (sizes : ∀ side,72*m<25*(frame.clean side).length+50)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (missing : ActualTailMissingSeed.MissingSeed first) : False := by
  rcases missing with noRed|noGreen
  · exact cycleFree (ActualAbsentSeedReturn.green_cycle_from_no_red_seed tail colour symmetric
      red green blue different sides exterior frame F first four sizes cycleFree (noRed false))
  · exact cycleFree (ActualAbsentSeedReturn.red_cycle_from_no_green_seed tail colour symmetric
      red green blue different sides exterior frame F first four sizes cycleFree (noGreen false))

theorem uniform_tail_bound_under_initial_data {m : Nat} (tail : 1499≤m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x∈initial i,∀ y∈initial (!i),x≠y)
    (initialIndependent : ∀ i,∀ x∈initial i,∀ y∈initial i,x≠y → colour x y≠blue)
    (initialLower : 4*m+1≤(pool initial).length)
    (stableCap : ∀ xs : List (Fin (8*m+1)),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠blue) → xs.length≤4*m-4)
    (dominant : CoreBudgetTail.dominantFloor m≤(RamseyC9.colourGraph colour symmetric blue).edgeCount) : MonochromaticCycle (2*m+1) colour := by
  apply Classical.byContradiction
  intro cycleFree
  obtain ⟨j,budget,large,cap,distinct,fullPaths,shortPaths,sparse,both,frame,sizes,upper,many,F,first,four,missing⟩ :=
    ActualTailMissingSeed.same_stage_missing_seed tail initial colour symmetric red green blue
      rg rb gb initialPaths initialDistinct initialApart initialIndependent cycleFree initialLower stableCap dominant
  exact close_cleaned_J tail colour symmetric red green blue rg _ _ frame F first four sizes cycleFree missing

#print axioms Erdos556External.ActualTailJClosure.uniform_tail_bound_under_initial_data

end Erdos556External.ActualTailJClosure

end Source_Erdos556External_ActualTailJClosure

section Source_Erdos556External_ActualTailWithoutStableCap

/-! Private #556, Christian Hissibini. CANDIDATE, not yet checked/admitted.
Consumer target for the stable-set lot: remove the supplied global
stable-set cap from the uniform J theorem. Initial actual blue paths,
the initial independent sides/order and the chosen-colour density are
still explicit premises. This is not the universal master statement.
-/
namespace Erdos556External.ActualTailWithoutStableCap
open Erdos556 Erdos556External BipartiteLayerTransport DominantBudgetRecruitment
open ReserveWindow798 ActualTailReturnFactory ActualTailFirstWindow ActualTailFourWindows
open ActualBipartiteLayers SaturatedExterior ExteriorPartitionBudget ActualTailJFromSparse
set_option autoImplicit false

theorem uniform_tail_bound_under_initial_paths {m : Nat} (tail : 1499≤m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x∈initial i,∀ y∈initial (!i),x≠y)
    (initialIndependent : ∀ i,∀ x∈initial i,∀ y∈initial i,x≠y → colour x y≠blue)
    (initialLower : 4*m+1≤(pool initial).length)
    (dominant : CoreBudgetTail.dominantFloor m≤(RamseyC9.colourGraph colour symmetric blue).edgeCount) :
    MonochromaticCycle (2*m+1) colour := by
  apply Classical.byContradiction
  intro cycleFree
  have stableCap := ActualOddStableCap.stable_cap (by omega : 10≤m) (Nat.le_refl (8*m+1))
    colour symmetric blue red green rb.symm gb.symm rg cycleFree
  exact cycleFree (ActualTailJClosure.uniform_tail_bound_under_initial_data tail initial colour symmetric
    red green blue rg rb gb initialPaths initialDistinct initialApart initialIndependent initialLower stableCap dominant)

#print axioms Erdos556External.ActualTailWithoutStableCap.uniform_tail_bound_under_initial_paths
end Erdos556External.ActualTailWithoutStableCap

end Source_Erdos556External_ActualTailWithoutStableCap

universe u v
set_option autoImplicit false
open Erdos556 Erdos556External
open BipartiteLayerTransport DominantBudgetRecruitment ReserveWindow798 ActualTailReturnFactory
open ActualTailFirstWindow ActualTailFourWindows ActualBipartiteLayers SaturatedExterior ExteriorPartitionBudget ActualTailJFromSparse

example :
∀ {N m : Nat} (ten : 10≤m) (many : 8*m+1≤N)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m+1) colour),
∀ xs : List (Fin N),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠red) → xs.length≤4*m-4 := @Erdos556External.ActualOddStableCap.stable_cap
#check @Erdos556External.ActualOddStableCap.stable_cap
#print axioms Erdos556External.ActualOddStableCap.stable_cap

example :
∀ {m : Nat} (tail : 1499≤m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (initialPaths : Erdos556External.BipartiteLayerTransport.ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x∈initial i,∀ y∈initial (!i),x≠y)
    (initialIndependent : ∀ i,∀ x∈initial i,∀ y∈initial i,x≠y → colour x y≠blue)
    (initialLower : 4*m+1≤(Erdos556External.BipartiteLayerTransport.pool initial).length)
    (dominant : CoreBudgetTail.dominantFloor m≤(RamseyC9.colourGraph colour symmetric blue).edgeCount),
Erdos556.MonochromaticCycle (2*m+1) colour := @Erdos556External.ActualTailWithoutStableCap.uniform_tail_bound_under_initial_paths
#check @Erdos556External.ActualTailWithoutStableCap.uniform_tail_bound_under_initial_paths
#print axioms Erdos556External.ActualTailWithoutStableCap.uniform_tail_bound_under_initial_paths
