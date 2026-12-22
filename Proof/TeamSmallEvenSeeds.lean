module
public meta import Lean.PrivateName
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import all C13BrandtOutsideDegree
import all C13PathsOnDisjointSets
import all TeamC36SeedPrelude
import all TeamC72Trim
import all C13BrandtBalancedRemainder
import all RamseyC9.LongCycleSaturation
import all C13HamiltonianPairRemainder
import all C13HamiltonianPredecessors

namespace Erdos556External.CyclicExchange
open Finset
open scoped BigOperators

/- Read A and B as the two bits of a cyclic word. The potential of
three successive positions cancels on summation of the local inequality. -/
private def potential (a a' b b' c c' : Bool) : Nat :=
  if a && a' then 0
  else if a || a' then
    (if b || b' then 2 else 4) - (if c || c' then 2 else 0)
  else if b && b' then 2
  else if b || b' then 4 - (if c || c' then 1 else 0)
  else 7 - (if c then 1 else 0) - (if c' then 1 else 0)

set_option maxHeartbeats 1000000 in
private theorem local_price : ∀ a a' b b' c c' d d' : Bool,
    ¬(a ∧ b) → ¬(a' ∧ b') → ¬(b ∧ c) → ¬(b' ∧ c') → ¬(c ∧ d) → ¬(c' ∧ d') →
    ¬(a ∧ c') → ¬(a' ∧ c) → ¬(b ∧ d') → ¬(b' ∧ d) →
    5*((if a then 1 else 0)+(if a' then 1 else 0)) + potential a a' b b' c c' ≤
      3 + 2*(if (a ∧ d') ∨ (a' ∧ d) then 1 else 0) + potential b b' c c' d d' := by
  intro a a' b b' c c' d d'
  cases a <;> cases a' <;> cases b <;> cases b' <;> cases c <;> cases c' <;>
    cases d <;> cases d' <;> decide +kernel

theorem exchange_bound {n : Nat} [NeZero n] {A B E : Finset (ZMod n)}
    (ha : ∀ i, i∈A → i+1∉A) (hb : ∀ i, i∈B → i+1∉B)
    (ab : ∀ i, i∈A → i+2∉B) (ba : ∀ i, i∈B → i+2∉A)
    (exchange : ∀ i, i∈E ↔ (i∈A ∧ i+3∈B) ∨ (i∈B ∧ i+3∈A)) :
    5*(A.card+B.card) ≤ 3*n+2*E.card := by
  let I := ZMod n
  let a (i : I) := decide (i∈A)
  let b (i : I) := decide (i∈B)
  let pay (i : I) := potential (a i) (b i) (a (i+1)) (b (i+1)) (a (i+2)) (b (i+2))
  let m (T : Finset I) (i : I) : Nat := if i∈T then 1 else 0
  have noAdj (S : Finset I) (h : ∀ i,i∈S → i+1∉S) (i : I) :
      ¬ (i∈S ∧ i+1∈S) := fun pair=>h i pair.1 pair.2
  have noCross (S T : Finset I) (h : ∀ i,i∈S → i+2∉T) (i : I) :
      ¬ (i∈S ∧ i+2∈T) := fun pair=>h i pair.1 pair.2
  have localBound (i : I) :
      5*(m A i + m B i) + pay i ≤ 3 + 2*m E i + pay (i+1) := by
    have one : (i+1)+1=i+2 := by rw [add_assoc,show (1:I)+1=2 by norm_num [I]]
    have two : (i+1)+2=i+3 := by rw [add_assoc,show (1:I)+2=3 by norm_num [I]]
    have three : (i+2)+1=i+3 := by rw [add_assoc,show (2:I)+1=3 by norm_num [I]]
    have step := local_price (a i) (b i) (a (i+1)) (b (i+1)) (a (i+2)) (b (i+2)) (a (i+3)) (b (i+3))
    simp only [a,b,decide_eq_true_eq] at step
    have count := step (noAdj A ha i) (noAdj B hb i)
      (by simpa only [one] using noAdj A ha (i+1)) (by simpa only [one] using noAdj B hb (i+1))
      (by simpa only [three] using noAdj A ha (i+2)) (by simpa only [three] using noAdj B hb (i+2))
      (noCross A B ab i) (noCross B A ba i)
      (by simpa only [two] using noCross A B ab (i+1)) (by simpa only [two] using noCross B A ba (i+1))
    simpa only [pay,one,two,a,b,m,exchange] using count
  have cancel : (∑ i, pay (i+1)) = ∑ i, pay i := Equiv.sum_comp (Equiv.addRight (1:I)) pay
  have count (S : Finset I) : ∑ i,m S i=S.card := by
    dsimp only [m]
    rw [←Finset.sum_filter]
    simp
  have total := sum_le_sum (s:=Finset.univ) (fun i _=>localBound i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_add_distrib,
    count A,count B,count E,cancel,sum_const_nat (fun _ _=>rfl),card_univ,show Fintype.card I=n from ZMod.card n] at total
  omega

#print axioms exchange_bound

end Erdos556External.CyclicExchange

/-! Christian Hissibini, private. If a rim omits exactly one vertex,
the absence of a (d+2)-cycle bounds that vertex's whole degree.
The chosen shift accounts for the two closing edges. -/
namespace Erdos556External.SmallEvenOneOutside

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleRotation_injective)
open C13PathsOnDisjointSets (On)
set_option autoImplicit false

macro "smallEvenOutsideDegreeFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BrandtOutsideDegree name.getId))

theorem cap (d : Nat) {n m : Nat} (G : Graph n) (R : Rim G m)
    (all : n=m+1) (length : d+1≤m) (x : Fin n) (fresh : x∉Set.range R.vertices)
    (avoid : ¬G.ContainsCycle (d+2)) : 2*G.degreeIn (List.finRange n) x≤m := by
  classical
  let H := relation G
  let S := (Finset.univ : Finset (Fin m)).filter (fun i=>H.Adj x (R.vertices i))
  let p (i : Fin m) := cycleStep i d
  have perm : Function.Injective p := by
    let a : Fin m := ⟨d,by omega⟩
    have proper (i : Fin m) : p i=cycleStep a i.val := by
      apply Fin.ext
      change (i.val+d)%m=(d+i.val)%m
      rw [Nat.add_comm]
    intro u v eq
    exact cycleRotation_injective a ((proper u).symm.trans (eq.trans (proper v)))
  let E : Fin m↪Fin m := ⟨p,perm⟩
  have rejects (i : Fin m) (hi : i∈S) (hj : p i∈S) : False := by
    obtain ⟨P⟩ := C13PathsOnDisjointSets.rim G R (show d<m by omega)
      (Or.inl (rfl : cycleStep i d=p i))
    let U : On H 0 x x {x} :=
      ⟨⟨fun _=>x,fun i j _=>(Fin.eq_zero i).trans (Fin.eq_zero j).symm,rfl,rfl,fun i=>Fin.elim0 i⟩,
       fun _=>rfl⟩
    have dis : Disjoint (Set.range R.vertices) ({x} : Set (Fin n)) :=
      Set.disjoint_left.mpr (fun v hv eq=>fresh (eq ▸ hv))
    exact avoid (C13PathsOnDisjointSets.closes G
      (C13PathsOnDisjointSets.connect P U dis (H.symmetric (Finset.mem_filter.mp hj).2))
      (Finset.mem_filter.mp hi).2)
  have separate : Disjoint S (S.map E) := Finset.disjoint_left.mpr (by
    intro y hy image
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp image
    exact rejects i hi hy)
  have card := Finset.card_le_card (Finset.subset_univ (S∪S.map E))
  rw [Finset.card_union_of_disjoint separate,Finset.card_map,Finset.card_univ,Fintype.card_fin] at card
  obtain ⟨T,nd,out,allOut,permutation,size⟩ :=
    RamseyC9.Graph.partition_around R.vertices R.vertices.injective
  have xIn := allOut x (fun i eq=>fresh ⟨i,eq.symm⟩)
  have singleton : T=[x] := by
    cases T with
    | nil => simp at xIn
    | cons y rest =>
      have empty : rest=[] := List.length_eq_zero_iff.mp (by
        change m+(rest.length+1)=n at size
        omega)
      subst rest
      have eq := List.mem_singleton.mp xIn
      rw [eq]
  have full := permutation.countP_eq (fun v=>decide (H.Adj x v))
  change H.degreeIn (List.finRange n) x=H.degreeIn (T++(List.finRange m).map R.vertices) x at full
  rw [singleton,H.degreeIn_append] at full
  have empty : H.degreeIn [x] x=0 := by simp [RamseyC9.Graph.degreeIn,H.loopless]
  rw [empty,Nat.zero_add] at full
  have actual : H.degreeIn ((List.finRange m).map R.vertices) x=S.card := by
    unfold RamseyC9.Graph.degreeIn
    rw [List.countP_map,List.countP_eq_length_filter]
    let p := fun i : Fin m=>decide (H.Adj x (R.vertices i))
    have map := List.toFinset_card_of_nodup ((List.nodup_finRange m).filter p)
    change _=((List.finRange m).filter p).length at map
    change ((List.finRange m).filter p).length=S.card
    rw [←map,List.toFinset_filter,show (List.finRange m).toFinset=Finset.univ by simp]
    simp only [S,p,decide_eq_true_eq]
  rw [actual,(smallEvenOutsideDegreeFact% Erdos556External.C13BrandtOutsideDegree.degree_eq) G x] at full
  omega

#print axioms cap
end Erdos556External.SmallEvenOneOutside

/-! Christian Hissibini, private. The physical-graph passage in
C13HamiltonianPredecessors.two only needs n ≥ 9 for HFSPredecessorPair.recruit.
Reuse that proof here to cover physical orders 13 and 14. -/
namespace Erdos556External.SmallEvenPredecessors
open C13HamiltonianPredecessors
open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open ExteriorBlockReduction
set_option autoImplicit false

theorem two {n : Nat} (G : Graph n) (room : 9≤n)
    (hamiltonian : G.ContainsCycle n) (absent : ¬G.ContainsCycle (n-1))
    (dense : (n-1)*(n-1)+4<4*G.edgeCount) : Nonempty (Two G) := by
  let H := relation G
  obtain ⟨f,inj,cycle⟩ := (C12RimSplice.exact_iff G).mpr hamiltonian
  let K := H.induced f
  have rim (i : Fin n) : K.Adj i (cycleStep i 1) := cycle i
  have no : ¬ContainsExact K (n-1) := by
    rintro ⟨g,once,links⟩
    exact absent ((C12RimSplice.exact_iff G).mp ⟨f∘g,inj.comp once,links⟩)
  have edges : K.edgeCount=G.edgeCount := by
    rw [(c9HamiltonFact% RamseyC9.Graph.edgeCount_of_spanning_labels) H f inj,edge_count G]
  have gap : n*(n-2)+1=(n-1)*(n-1) := by
    obtain ⟨q,h⟩ := Nat.exists_eq_add_of_le (show 2≤n by omega)
    rw [h]
    rw [show 2+q-1=q+1 by omega]
    simp only [Nat.add_sub_cancel_left]
    ring
  obtain ⟨P⟩ := HFSPredecessorPair.recruit K (by omega) rim no (by omega)
  let R : Rim G (n-2) := ⟨⟨f∘P.cycle,inj.comp P.injective⟩,by
    intro i j next
    have equal : j=Erdos556.next i := Fin.ext next
    subst j
    exact P.rim i⟩
  have firstFresh : f P.a∉Set.range R.vertices :=
    fun ⟨i,eq⟩=>P.outsideA i (inj eq.symm)
  have secondFresh : f P.b∉Set.range R.vertices :=
    fun ⟨i,eq⟩=>P.outsideB i (inj eq.symm)
  have degree (i : Fin n) : K.degreeIn (List.finRange n) i=H.degreeIn (List.finRange n) (f i) :=
    (c9HamiltonFact% RamseyC9.Graph.degreeIn_spanning_labels) H f inj i
  have lower := P.degrees
  rw [degree,degree] at lower
  exact ⟨⟨R,f P.a,f P.b,fun eq=>P.different (inj eq),P.adjacent,firstFresh,secondFresh,lower⟩⟩


#print axioms two
end Erdos556External.SmallEvenPredecessors


/-! Circumference bound for the two exceptional orders of C18. -/
namespace Erdos556External.TeamC18SeedPrelude

open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

export TeamC36SeedPrelude (NearQuarter BoolBipartite exists_terminal_induced)

private theorem small_block {s : Nat} (B : Graph s) (small : s ≤ 17) :
    2 * B.edgeCount ≤ 17 * (s - 1) := by
  have sum := B.degree_sum (List.finRange s)
  rw [B.edgeCountIn_finRange] at sum
  have sumBound : ∀ names : List (Fin s),
      (names.map (B.degreeIn (List.finRange s))).sum ≤ names.length * (s - 1) := by
    intro names
    induction names with
    | nil => simp
    | cons v tail ih =>
      have member : v ∈ List.finRange s := by simp
      have deg := B.degreeIn_le_pred_length member
      rw [List.length_finRange] at deg
      simpa only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul, Nat.add_comm]
        using Nat.add_le_add ih deg
  have bounded := sumBound (List.finRange s)
  rw [List.length_finRange] at bounded
  exact (show 2 * B.edgeCount ≤ s * (s - 1) by omega).trans
    (Nat.mul_le_mul_right (s - 1) small)

theorem connected_block_bound {s : Nat} (B : Graph s) (connected : B.IsTwoConnected)
    (avoidLong : ¬ B.HasCycleAtLeast 18) : 2 * B.edgeCount ≤ 17 * (s - 1) := by
  by_cases small : s ≤ 17
  · exact small_block B small
  · have large : 18 ≤ s := by omega
    have cap := KopylovEven.kopylov_even (m := 9) B (by decide) large connected avoidLong
    have first : Nat.choose 10 2 = 45 := by decide
    have second : Nat.choose 16 2 = 120 := by decide
    rw [first, second, show s - 9 - 1 = s - 10 by omega,
      show s - 2 * 9 + 2 = s - 16 by omega] at cap
    change B.edgeCount ≤ max (45 + 8 * (s - 10)) (120 + 2 * (s - 16)) at cap
    by_cases ordering : 45 + 8 * (s - 10) ≤ 120 + 2 * (s - 16)
    · rw [max_eq_right ordering] at cap
      omega
    · rw [max_eq_left (by omega)] at cap
      omega

theorem long_cycle {n : Nat} (G : Graph n)
    (dense : 17 * (n - 1) < 2 * G.edgeCount) : G.HasCycleAtLeast 18 := by
  by_contra absent
  exact (Nat.not_lt_of_ge (TeamC36SeedPrelude.circumference_bound G (by decide) absent
    (fun _ B => connected_block_bound B))) dense

#print axioms long_cycle
end Erdos556External.TeamC18SeedPrelude





/-! Private Erdős #556 collaboration under Christian Hissibini. Find an
actual 9×9 cut with at most 7 missing edges and close the path of
length 17 on a retained edge. No approximation to the bipartition or
the induced graph enters the proof. -/
namespace Erdos556External.TeamC18Bipartite

open RamseyC9 ExteriorBlockReduction C13BipartiteDefects
open scoped BigOperators
set_option autoImplicit false

private theorem rooted_subset {n k : Nat} (S : Finset (Fin n)) (x : Fin n) (xIn : x∈S)
    (enough : k+1≤S.card) :
    ∃ A : Fin (k+1) ↪ Fin n,A 0=x ∧ (∀ i,A i∈S) := by
  classical
  have count : (S.erase x).card+1=S.card := Finset.card_erase_add_one xIn
  obtain ⟨tail,sub,size⟩ := Finset.exists_subset_card_eq (s:=S.erase x) (n:=k) (by omega)
  have exactly : Fintype.card (↥(tail : Set (Fin n)))=k := (Fintype.card_coe tail).trans size
  let e : Fin k ≃ ↥(tail : Set (Fin n)) :=
    (finCongr exactly.symm).trans (Fintype.equivFin _).symm
  let label : Fin (k+1)→Fin n := Fin.cases x (fun j=>(e j).val)
  have survive (j : Fin k) : (e j).val∈S.erase x := sub (e j).property
  have inject : Function.Injective label := by
    intro u v eq
    induction u using Fin.cases <;> induction v using Fin.cases
    · rfl
    · rename_i j
      have h : x=(e j).val := eq
      exact ((Finset.mem_erase.mp (survive j)).1 h.symm).elim
    · rename_i j
      have h : (e j).val=x := eq
      exact ((Finset.mem_erase.mp (survive j)).1 h).elim
    rename_i i j
    exact congrArg Fin.succ (e.injective (Subtype.ext eq))
  refine ⟨⟨label,inject⟩,rfl,?_⟩
  intro i
  induction i using Fin.cases with
  | zero => exact xIn
  | succ j => exact Finset.mem_of_mem_erase (survive j)

private theorem side_capacity {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ x y,G.Adj x y → part x≠part y) (c : Bool)
    (long : G.HasCycleAtLeast 19) : 9≤(side part c).card := by
  classical
  obtain ⟨len,lower,cycle,injective,rim⟩ := long
  let e (i : Fin 9) : Fin len := ⟨2*i.val,by have := i.isLt;omega⟩
  let o (i : Fin 9) : Fin len := ⟨2*i.val+1,by have := i.isLt;omega⟩
  have pair (i : Fin 9) : G.Adj (cycle (e i)) (cycle (o i)) := by
    have shift : cycleStep (e i) 1=o i := by
      apply Fin.ext
      change (2*i.val+1)%len=2*i.val+1
      exact Nat.mod_eq_of_lt (by have := i.isLt;omega)
    simpa only [shift] using rim (e i)
  let chosen (i : Fin 9) := if part (cycle (e i))=c then e i else o i
  let pick (i : Fin 9) := cycle (chosen i)
  have place (i : Fin 9) : part (pick i)=c := by
    unfold pick chosen
    split
    · assumption
    · rename_i wrong
      have opposite := proper _ _ (pair i)
      cases atEven : part (cycle (e i)) <;>
        cases atOdd : part (cycle (o i)) <;> cases c <;> simp_all
  have oneToOne : Function.Injective pick := by
    intro i j same
    have hit := congrArg Fin.val (injective same)
    unfold chosen at hit
    split at hit <;> split at hit <;> apply Fin.ext <;>
      dsimp only [e,o] at hit <;> omega
  have subset : (Finset.univ.image pick : Finset (Fin n))⊆side part c := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (member part c _).mpr (place i)
  have count := Finset.card_le_card subset
  rwa [Finset.card_image_of_injective _ oneToOne,Finset.card_univ,Fintype.card_fin] at count

private noncomputable def boolean {n : Nat} (G : Graph n) : RamseyC12.Graph n := by
  classical
  refine ⟨fun x y=>decide (G.Adj x y),?_,?_⟩
  · intro x y
    by_cases edge : G.Adj x y
    · simp [edge,G.symmetric edge]
    · have reverse : ¬ G.Adj y x := fun h=>edge (G.symmetric h)
      simp [edge,reverse]
  · intro x
    simp [G.loopless x]

private theorem cycle_of_rectangle {n : Nat} (G : Graph n) (X Y : Finset (Fin n))
    (xCount : X.card=9) (yCount : Y.card=9) (separate : Disjoint X Y)
    (budget : (TeamC72Trim.missing (boolean G).adj X Y).card+2≤9) :
    ContainsExact G 18 := by
  classical
  let H := boolean G
  change (TeamC72Trim.missing H.adj X Y).card+2≤9 at budget
  have present : ∃ x∈X,∃ y∈Y,G.Adj x y := by
    by_contra! none
    have allMissing : TeamC72Trim.missing H.adj X Y = X ×ˢ Y := by
      ext p
      simp only [TeamC72Trim.missing, Finset.mem_filter]
      constructor
      · exact And.left
      · intro cross
        obtain ⟨left,right⟩ := Finset.mem_product.mp cross
        have absent := none p.1 left p.2 right
        exact ⟨cross,by change decide (G.Adj p.1 p.2)=false; exact decide_eq_false absent⟩
    change (TeamC72Trim.missing H.adj X Y).card+2≤9 at budget
    rw [allMissing,Finset.card_product,xCount,yCount] at budget
    omega
  obtain ⟨x,hx,y,hy,edge⟩ := present
  obtain ⟨A,firstA,inX⟩ :=
    rooted_subset
      (k:=8) X x hx (by omega)
  obtain ⟨B,firstB,inY⟩ :=
    rooted_subset
      (k:=8) Y y hy (by omega)
  have outside : Disjoint (Set.range A) (Set.range B) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨i,rfl⟩ ⟨j,same⟩
    exact Finset.disjoint_left.mp separate (inX i) (same ▸ inY j)
  let relabel : (Fin 9 × Fin 9) ↪ (Fin n × Fin n) :=
    ⟨fun xy=>(A xy.1,B xy.2),by
      intro p q hit
      exact Prod.ext (A.injective (congrArg Prod.fst hit)) (B.injective (congrArg Prod.snd hit))⟩
  have included : (C13BrandtPrescribedBipartite.absent H A B).map relabel ⊆
      TeamC72Trim.missing H.adj X Y := by
    intro p hp
    obtain ⟨⟨i,j⟩,missing,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨inX i,inY j⟩,(Finset.mem_filter.mp missing).2⟩
  have enough := Finset.card_le_card included
  rw [Finset.card_map] at enough
  obtain ⟨Q⟩ := C13BrandtPrescribedBipartite.from_zero H A B outside (by omega)
  have start : Q.vertex 0=x := Q.first.trans firstA
  have finish : Q.vertex (Fin.last 17)=y := Q.last.trans firstB
  let path : G.SimplePath 17 x y :=
    ⟨Q.vertex,Q.injective,start,finish,fun i=>of_decide_eq_true (Q.consecutive i)⟩
  exact ⟨path.vertex,path.injective,G.cycle_embedding_of_closed_path path (G.symmetric edge)⟩

theorem bipartite {n : Nat} (G : Graph n) (lower : 19≤n)
    (dense : TeamC18SeedPrelude.NearQuarter 0 G) (split : TeamC18SeedPrelude.BoolBipartite G)
    (long : G.HasCycleAtLeast 19) : ContainsExact G 18 := by
  classical
  obtain ⟨part,proper⟩ := split
  let A := side part false
  let B := side part true
  let H := boolean G
  have counts : (TeamC72Trim.missing H.adj A B).card =
      ∑ x∈A,(defects G part false x).card := by
    unfold TeamC72Trim.missing
    simp only [Finset.card_eq_sum_ones]
    rw [Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [←Finset.sum_filter]
    have row : B.filter (fun y=>H.adj x y=false) = defects G part false x := by
      ext y
      simp [B,H,boolean,defects_spec]
    rw [row]
  have ledger := oriented G part proper false
  change G.edgeCount+(∑ x∈A,(defects G part false x).card)=A.card*B.card at ledger
  rw [←counts] at ledger
  have size : A.card+B.card=n := size_sum part false
  have deficit := TeamC72Trim.deficit (n:=n) (e:=G.edgeCount)
    (by omega) size (by omega) (by simpa [TeamC18SeedPrelude.NearQuarter] using dense)
  have left : 9≤A.card := side_capacity G part proper false long
  have right : 9≤B.card := side_capacity G part proper true long
  obtain ⟨X,subX,Y,subY,xCount,yCount,window⟩ :=
    TeamC72Trim.trim H.adj A B 9 (by decide) left right (by omega)
  have disjoint : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro v hx hy
    exact Bool.false_ne_true (((member part false _).mp (subX hx)).symm.trans
      ((member part true _).mp (subY hy)))
  exact cycle_of_rectangle G X Y xCount yCount disjoint window

#print axioms bipartite

end Erdos556External.TeamC18Bipartite


/-! Private Erdős #556 collaboration under Christian Hissibini.
Reuse both HFS predecessor constructions and the dense bipartite
closure. Only the odd Hamiltonian boundary at order 19 is assumed. -/
namespace Erdos556External.TeamC18Hamiltonian

open RamseyC12 C12RostaFrame C12ShortCircumference
set_option autoImplicit false

macro "brandtDescentFactSmall18%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BrandtDescent name.getId))
macro "teamBipartiteFactSmall18%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `TeamSmallEvenSeeds name.getId))

def Base19 : Prop :=
  ∀ G : Graph 19, ¬ (relation G).Bipartite →
    18*18+4 < 4*G.edgeCount → G.ContainsCycle 19 → G.ContainsCycle 18

private theorem identity_rim {n m : Nat} (G : Graph n) (R : Rim G m) :
    (G.induced R.vertices R.vertices.injective).ContainsCycle m :=
  ⟨id,Function.injective_id,fun i j next=>R.follows i j next⟩

private theorem transport {n m : Nat} (G : Graph n) (E : Fin m↪Fin n)
    (cycle : (G.induced E E.injective).ContainsCycle 18) : G.ContainsCycle 18 := by
  obtain ⟨f,once,links⟩ := cycle
  exact ⟨E∘f,E.injective.comp once,links⟩

private theorem dense_spanning_bipartite {n : Nat} (G : Graph n)
    (large : 19≤n) (_limit : n≤35) (bip : (relation G).Bipartite)
    (dense : (n-1)*(n-1)+4<4*G.edgeCount) (full : G.ContainsCycle n) :
    G.ContainsCycle 18 := by
  have density : TeamC18SeedPrelude.NearQuarter 0 (relation G) := by
    unfold TeamC18SeedPrelude.NearQuarter
    simpa [edge_count G] using dense
  obtain ⟨cycle,distinct,rim⟩ := (C12RimSplice.exact_iff G).mpr full
  have internal : (relation G).HasCycleAtLeast 19 := ⟨n,large,cycle,distinct,rim⟩
  exact (C12RimSplice.exact_iff G).mp
    (TeamC18Bipartite.bipartite (relation G) large density bip internal)

theorem on_boolean (base : Base19) :
    ∀ {n : Nat} (G : Graph n), 19≤n → n≤35 →
    ¬ (relation G).Bipartite → (n-1)*(n-1)+4<4*G.edgeCount →
    G.ContainsCycle n → G.ContainsCycle 18 := by
  classical
  intro n G large limit odd dense hamiltonian
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n=19
    · subst n
      exact base G odd dense hamiltonian
    by_contra avoid
    by_cases found : G.ContainsCycle (n-1)
    · obtain ⟨f,once,links⟩ := found
      let R : Rim G (n-1) := ⟨⟨f,once⟩,links⟩
      let J := G.induced R.vertices R.vertices.injective
      obtain ⟨a,range⟩ := C13HamiltonianPredecessors.one G (by omega) R
      have outside : a∉Set.range R.vertices := fun h=>(range a).mp h rfl
      have degree := SmallEvenOneOutside.cap 16 G R (by omega : n=(n-1)+1)
        (by omega) a outside avoid
      have payment := (brandtDescentFactSmall18% Erdos556External.C13BrandtDescent.remove_edge_count)
        G a R.vertices range
      have remDense : (n-1-1)*(n-1-1)+4<4*J.edgeCount :=
        Order144Arithmetic.preserve_after_low_degree_deletion
          (n:=n-1) (by omega) dense degree payment
      have hJ := identity_rim G R
      by_cases bip : (relation J).Bipartite
      · exact avoid (transport G R.vertices
          (dense_spanning_bipartite J (by omega) (by omega) bip remDense hJ))
      exact avoid (transport G R.vertices
        (ih (n-1) (by omega) J (by omega) (by omega) bip remDense hJ))
    obtain ⟨P⟩ := C13HamiltonianPredecessors.two G (by omega) hamiltonian found dense
    by_cases n74 : n=20
    · have cycle := C12RimSplice.exactRim G P.retained
      exact avoid (show G.ContainsCycle 18 from (show n-2=18 by omega) ▸ cycle)
    let J := G.induced P.retained.vertices P.retained.vertices.injective
    have remDense := C13HamiltonianPairRemainder.density G (by omega) P found odd dense
    have hJ := identity_rim G P.retained
    by_cases bip : (relation J).Bipartite
    · exact avoid (transport G P.retained.vertices
        (dense_spanning_bipartite J (by omega) (by omega) bip remDense hJ))
    exact avoid (transport G P.retained.vertices
      (ih (n-2) (by omega) J (by omega) (by omega) bip remDense hJ))

theorem hamiltonian (base : Base19) {n : Nat} (G : RamseyC9.Graph n)
    (large : 19≤n) (limit : n≤35) (density : TeamC18SeedPrelude.NearQuarter 0 G)
    (nonbip : ¬TeamC18SeedPrelude.BoolBipartite G) (full : ExteriorBlockReduction.ContainsExact G n) :
    ExteriorBlockReduction.ContainsExact G 18 := by
  classical
  let H := (teamBipartiteFactSmall18% Erdos556External.TeamC18Bipartite.boolean) G
  have same : relation H=G := by
    dsimp only [H,C12ShortCircumference.relation]
    cases G
    congr 1
    funext x y
    apply propext
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  have fullH : H.ContainsCycle n := (C12RimSplice.exact_iff H).mp (same.symm ▸ full)
  have odd : ¬(relation H).Bipartite := by
    rw [same]
    exact nonbip
  have denseH : (n-1)*(n-1)+4<4*H.edgeCount := by
    rw [←edge_count H,same]
    simpa [TeamC18SeedPrelude.NearQuarter] using density
  exact same ▸ (C12RimSplice.exact_iff H).mpr
    (on_boolean base H large limit odd denseH fullH)

#print axioms on_boolean
#print axioms hamiltonian
end Erdos556External.TeamC18Hamiltonian


/-! Private Erdős #556 collaboration under Christian Hissibini.
The two exterior vertices replace two actual consecutive rim vertices. -/
namespace Erdos556External.TeamC18Swap

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add)
set_option autoImplicit false

theorem replace (G : Graph 19) (R : Rim G 17) (a b : Fin 19)
    (different : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) (i : Fin 17)
    (left : (relation G).Adj (R.vertices i) a)
    (right : (relation G).Adj b (R.vertices (cycleStep i 3))) :
    ∃ T : Rim G 17, (R.vertices (cycleStep i 1))∉Set.range T.vertices ∧
      (R.vertices (cycleStep i 2))∉Set.range T.vertices := by
  let j₁ := cycleStep i 1
  let j₂ := cycleStep i 2
  let j₃ := cycleStep i 3
  have ij₁ : i≠j₁ := by
    intro e
    have h := congrArg Fin.val e
    change i.val=(i.val+1)%17 at h
    have := i.isLt
    omega
  have ij₂ : i≠j₂ := by
    intro e
    have h := congrArg Fin.val e
    change i.val=(i.val+2)%17 at h
    have := i.isLt
    omega
  have j₁j₂ : j₁≠j₂ := by
    intro e
    have h := congrArg Fin.val e
    change (i.val+1)%17=(i.val+2)%17 at h
    have := i.isLt
    omega
  have j₃j₁ : j₃≠j₁ := by
    intro e
    have h := congrArg Fin.val e
    change (i.val+3)%17=(i.val+1)%17 at h
    have := i.isLt
    omega
  have j₃j₂ : j₃≠j₂ := by
    intro e
    have h := congrArg Fin.val e
    change (i.val+3)%17=(i.val+2)%17 at h
    have := i.isLt
    omega
  have s₁ : cycleStep j₁ 1=j₂ := cycleStep_add i 1 1
  have s₂ : cycleStep j₂ 1=j₃ := cycleStep_add i 2 1
  have step_inj (x y : Fin 17) (h : cycleStep x 1=cycleStep y 1) : x=y := by
    apply Fin.ext
    have eq := congrArg Fin.val h
    change (x.val+1)%17=(y.val+1)%17 at eq
    have := x.isLt
    have := y.isLt
    omega
  let f (j : Fin 17) := if j=j₁ then a else if j=j₂ then b else R.vertices j
  have old_ne_a (j : Fin 17) : R.vertices j≠a := fun e=>ao ⟨j,e⟩
  have old_ne_b (j : Fin 17) : R.vertices j≠b := fun e=>bo ⟨j,e⟩
  have inj : Function.Injective f := by
    intro x y same
    by_cases x1 : x=j₁ <;> by_cases x2 : x=j₂ <;>
      by_cases y1 : y=j₁ <;> by_cases y2 : y=j₂
    all_goals
      simp only [f,j₁j₂.symm,x1,x2,y1,y2,ite_true,ite_false] at same
      first
      | exact (j₁j₂ (x1.symm.trans x2)).elim
      | exact (j₁j₂ (y1.symm.trans y2)).elim
      | exact x1.trans y1.symm
      | exact x2.trans y2.symm
      | exact (different same).elim
      | exact (different same.symm).elim
      | exact (old_ne_a _ same).elim
      | exact (old_ne_a _ same.symm).elim
      | exact (old_ne_b _ same).elim
      | exact (old_ne_b _ same.symm).elim
      | exact R.vertices.injective same
  have next (j : Fin 17) : (relation G).Adj (f j) (f (cycleStep j 1)) := by
    by_cases ji : j=i
    · subst j
      simpa only [f,ij₁,ij₂,ite_false,show cycleStep i 1=j₁ from rfl,ite_true] using left
    by_cases j1 : j=j₁
    · subst j
      simpa only [f,s₁,j₁j₂.symm,ite_true,ite_false] using ab
    by_cases j2 : j=j₂
    · subst j
      simpa only [f,s₂,j₁j₂.symm,j₃j₁,j₃j₂,ite_true,ite_false] using right
    have n1 : cycleStep j 1≠j₁ := fun e=>ji (step_inj j i e)
    have n2 : cycleStep j 1≠j₂ := fun e=>j1 (step_inj j j₁ (e.trans s₁.symm))
    have adj : (relation G).Adj (R.vertices j) (R.vertices (cycleStep j 1)) :=
      R.follows j _ rfl
    simpa only [f,j1,j2,n1,n2,ite_false] using adj
  let T : Rim G 17 := ⟨⟨f,inj⟩,fun x y hy=>by
    have eq : y=cycleStep x 1 := Fin.ext hy
    subst y
    exact next x⟩
  refine ⟨T,?_,?_⟩
  · rintro ⟨j,h⟩
    change f j=R.vertices j₁ at h
    by_cases j1 : j=j₁ <;> by_cases j2 : j=j₂
    all_goals
      simp only [f,j₁j₂.symm,j1,j2,ite_true,ite_false] at h
      first
      | exact old_ne_a _ h.symm
      | exact old_ne_b _ h.symm
      | exact j1 (R.vertices.injective h)
  · rintro ⟨j,h⟩
    change f j=R.vertices j₂ at h
    by_cases j1 : j=j₁ <;> by_cases j2 : j=j₂
    all_goals
      simp only [f,j₁j₂.symm,j1,j2,ite_true,ite_false] at h
      first
      | exact old_ne_a _ h.symm
      | exact old_ne_b _ h.symm
      | exact j2 (R.vertices.injective h)

#print axioms replace

/-- Total degree of the two physical omissions of a 17-cycle. -/
noncomputable def pairWeight (G : Graph 19) (a b : Fin 19) : Nat :=
  (relation G).degreeIn (List.finRange 19) a + (relation G).degreeIn (List.finRange 19) b

def Maximal (G : Graph 19) (P : C13HamiltonianPredecessors.Two G) : Prop :=
  ∀ Q : C13HamiltonianPredecessors.Two G, pairWeight G Q.first Q.second ≤
    pairWeight G P.first P.second

theorem recruit_maximal (G : Graph 19) (hamiltonian : G.ContainsCycle 19)
    (absent : ¬G.ContainsCycle 18) (dense : 18*18+4<4*G.edgeCount) :
    ∃ P : C13HamiltonianPredecessors.Two G, Maximal G P := by
  classical
  obtain ⟨P⟩ := C13HamiltonianPredecessors.two G (by omega) hamiltonian absent dense
  let admissible (w : Nat) := ∃ P : C13HamiltonianPredecessors.Two G,
    pairWeight G P.first P.second=w
  have witness : admissible (pairWeight G P.first P.second) := ⟨P,rfl⟩
  have bound (a b : Fin 19) : pairWeight G a b≤38 := by
    have ca := List.countP_le_length (p:=fun v=>decide ((relation G).Adj a v))
      (l:=List.finRange 19)
    have cb := List.countP_le_length (p:=fun v=>decide ((relation G).Adj b v))
      (l:=List.finRange 19)
    rw [List.length_finRange] at ca cb
    change (relation G).degreeIn (List.finRange 19) a≤19 at ca
    change (relation G).degreeIn (List.finRange 19) b≤19 at cb
    unfold pairWeight
    omega
  obtain ⟨M,top⟩ := Nat.findGreatest_spec (P:=admissible) (bound P.first P.second) witness
  refine ⟨M,fun Q=>?_⟩
  rw [top]
  exact Nat.le_findGreatest (P:=admissible) (bound Q.first Q.second) ⟨Q,rfl⟩

theorem maximal_swap (G : Graph 19) (P : C13HamiltonianPredecessors.Two G)
    (maximal : Maximal G P) (i : Fin 17)
    (x y : Fin 19) (different : x≠y)
    (xOff : x∉Set.range P.retained.vertices) (yOff : y∉Set.range P.retained.vertices)
    (xy : (relation G).Adj x y)
    (left : (relation G).Adj (P.retained.vertices i) x)
    (right : (relation G).Adj y (P.retained.vertices (cycleStep i 3))) :
    pairWeight G (P.retained.vertices (cycleStep i 1)) (P.retained.vertices (cycleStep i 2))
      ≤ pairWeight G P.first P.second := by
  set u := P.retained.vertices (cycleStep i 1)
  set v := P.retained.vertices (cycleStep i 2)
  by_contra! h
  obtain ⟨T,uOff,vOff⟩ := replace G P.retained x y different xOff yOff xy i left right
  have uv : (relation G).Adj u v := P.retained.follows _ _ (congrArg Fin.val (cycleStep_add i 1 1).symm)
  have lower : 19-3 ≤ pairWeight G u v := by
    have p := P.lower
    change 19-3 ≤ pairWeight G P.first P.second at p
    omega
  exact (Nat.not_le_of_lt h) (maximal
    ⟨T,u,v,fun e=>(relation G).loopless u (e.symm ▸ uv),uv,uOff,vOff,lower⟩)

#print axioms recruit_maximal
#print axioms maximal_swap


end Erdos556External.TeamC18Swap


/-! Private Erdős #556 collaboration under Christian Hissibini.
Degree count on the retained (cyclic) 17 vertices of a predecessor pair. -/
namespace Erdos556External.TeamC18PairCount

open Finset
open scoped BigOperators

abbrev I := ZMod 17

def shift (S : Finset I) (k : I) : Finset I :=
  S.map (Equiv.addRight k).toEmbedding

theorem shifted {S : Finset I} {k x : I} : x ∈ shift S k ↔ x-k ∈ S := by
  simp only [shift,mem_map,Equiv.toEmbedding_apply]
  change (∃ y∈S, y+k=x) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨x-k, hx, sub_add_cancel _ _⟩

@[simp] theorem shift_card (S : Finset I) (k : I) : (shift S k).card = S.card :=
  card_map _

@[simp] theorem shift_zero (S : Finset I) : shift S 0 = S := by
  ext x
  simp [shifted]

theorem shift_add (S : Finset I) (j k : I) : shift (shift S j) k = shift S (j+k) := by
  ext x
  simp [shifted, sub_sub, add_comm]

theorem disjoint_shift {S T : Finset I} (h : Disjoint S T) (k : I) :
    Disjoint (shift S k) (shift T k) := by
  rw [disjoint_left] at ⊢ h
  exact fun _ x y => h (shifted.mp x) (shifted.mp y)

theorem card_bound (S : Finset I) : S.card ≤ 17 := by
  simpa [ZMod.card] using card_le_univ S

theorem card_independent {S : Finset I} (h : Disjoint S (shift S 1)) :
    S.card≤8 := by
  have b := card_bound (S ∪ shift S 1)
  rw [card_union_of_disjoint h, shift_card] at b
  omega

def exchangeable (A B : Finset I) : Finset I :=
  (A ∩ shift B (-3)) ∪ (B ∩ shift A (-3))

theorem exchange_bound {A B : Finset I}
    (ha : Disjoint A (shift A 1)) (hb : Disjoint B (shift B 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A) :
    5*(A.card+B.card) ≤ 51+2*(exchangeable A B).card := by
  apply CyclicExchange.exchange_bound
  · exact fun i hi hj=>disjoint_left.mp ha hj (shifted.mpr (by simpa using hi))
  · exact fun i hi hj=>disjoint_left.mp hb hj (shifted.mpr (by simpa using hi))
  · exact fun i hi hj=>disjoint_left.mp ab (shifted.mpr (by simpa using hi)) hj
  · exact fun i hi hj=>disjoint_left.mp ba (shifted.mpr (by simpa using hi)) hj
  · intro i
    simp only [exchangeable,mem_union,mem_inter,shifted,sub_neg_eq_add]

#print axioms exchange_bound

theorem low_sum_cap {A B : Finset I} {deg : I→Nat}
    (ha : Disjoint A (shift A 1)) (hb : Disjoint B (shift B 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A)
    (mass : A.card+B.card=14)
    (general : ∀ i, deg (i+1)+deg (i+2)≤19)
    (cheap : ∀ i ∈ exchangeable A B, deg (i+1)+deg (i+2)≤16) :
    2*((∑ i, deg i)+16)≤330 := by
  classical
  let S := exchangeable A B
  have c : 10≤S.card := by
    have key := exchange_bound ha hb ab ba
    change 5*(A.card+B.card)≤51+2*S.card at key
    omega
  let f : I→Nat := fun i=>deg (i+1)+deg (i+2)
  have low : ∑ i ∈ S, f i ≤ S.card * 16 := by
    calc
      ∑ i ∈ S, f i ≤ ∑ _ ∈ S, 16 := sum_le_sum cheap
      _ = _ := sum_const_nat (fun _ _=>rfl)
  have high : ∑ i ∈ Sᶜ, f i ≤ (17-S.card)*19 := by
    calc
      ∑ i ∈ Sᶜ, f i ≤ ∑ _ ∈ Sᶜ, 19 := sum_le_sum (fun i _=>general i)
      _ = _ := by rw [sum_const_nat (fun _ _=>rfl),card_compl,ZMod.card]
  have part := sum_sdiff (f:=f) (subset_univ S)
  rw [show (Finset.univ \ S) = Sᶜ from rfl] at part
  have shift1 := Equiv.sum_comp (Equiv.addRight (1:I)) deg
  have shift2 := Equiv.sum_comp (Equiv.addRight (2:I)) deg
  have total : ∑ i, f i = 2*∑ i, deg i := by
    dsimp only [f]
    rw [sum_add_distrib]
    change (∑ i, deg (i+1)) + (∑ i, deg (i+2)) = _
    change (∑ i, deg (i+1)) = _ at shift1
    change (∑ i, deg (i+2)) = _ at shift2
    rw [shift1,shift2]
    omega
  rw [total] at part
  have := card_bound S
  omega

#print axioms low_sum_cap

end Erdos556External.TeamC18PairCount


/-! Private Erdős #556 collaboration under Christian Hissibini.
The extremal contact pattern on 17 vertices and its exact finite sums. -/
namespace Erdos556External.TeamC18PairCount

open Finset
open scoped BigOperators

def maximumIndependent : Finset I :=
  univ.filter fun i=>i.val<16 ∧ i.val%2=0

def oppositeMax : Finset I :=
  (shift maximumIndependent 2 ∪ shift maximumIndependent (-2))ᶜ

theorem cardinalities :
    maximumIndependent.card=8 ∧ oppositeMax.card=7 ∧
    (exchangeable maximumIndependent oppositeMax).card=12 := by
  decide

theorem classify (A : Finset I) (ha : Disjoint A (shift A 1)) (max : A.card=8) :
    ∃ d : I, shift A d = maximumIndependent := by
  have na : (A ∪ shift A 1)ᶜ.card = 1 := by
    rw [card_compl,ZMod.card,card_union_of_disjoint ha,shift_card,max]
  obtain ⟨p,hp⟩ := card_eq_one.mp na
  let d : I := 16-p
  let T := shift A d
  have ht : Disjoint T (shift T 1) := by
    dsimp only [T]
    rw [shift_add, add_comm d 1, ←shift_add]
    exact disjoint_shift ha d
  have hgap (x : I) : (x∉T ∧ x∉shift T 1) ↔ x=16 := by
    have h : x-d ∈ (A ∪ shift A 1)ᶜ ↔ x-d=p := by rw [hp,mem_singleton]
    rw [mem_compl,mem_union,not_or,shifted] at h
    rw [show x-d-1=x-1-d by rw [sub_sub,sub_sub,add_comm d 1]] at h
    change (x∉shift A d ∧ x∉shift (shift A d) 1) ↔ _
    rw [shifted,shifted,shifted,h]
    dsimp only [d]
    rw [sub_eq_iff_eq_add,add_sub_cancel]
  have band : ∀ (k : Nat), k<16 → ((k:I) ∈ T ↔ k%2=0) := by
    intro k
    induction k with
    | zero =>
      intro _
      have absent := ((hgap 16).mpr rfl).1
      have s0 : (0:I)∉shift T 1 := by
        rw [shifted,show (0:I)-1=16 by decide]
        exact absent
      have t0 : (0:I)∈T := by
        by_contra h
        have contra := (hgap 0).mp ⟨h,s0⟩
        exact (by decide : (0:I)≠16) contra
      simp [t0]
    | succ k ih =>
      intro hk
      have prev := ih (by omega)
      have noGap : (↑(k+1):I) ≠ 16 := by
        intro contra
        have val := congrArg ZMod.val contra
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k+1<17)] at val
        change k+1=16 at val
        omega
      have s : (↑(k+1):I) ∈ shift T 1 ↔ (k:I)∈T := by
        rw [shifted,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      have flip : (↑(k+1):I) ∈ T ↔ (k:I)∉T := by
        refine ⟨fun y x=>(disjoint_left.mp ht y) (s.mpr x),fun x=>?_⟩
        by_contra y
        exact noGap ((hgap _).mp ⟨y,fun w=>x (s.mp w)⟩)
      have parity : ¬ k%2=0 ↔ (k+1)%2=0 := by omega
      exact flip.trans ((not_congr prev).trans parity)
  refine ⟨d,?_⟩
  change T = _
  ext x
  simp only [maximumIndependent,mem_filter,mem_univ,true_and]
  have z := ZMod.val_lt x
  by_cases small : x.val<16
  · have out := band x.val small
    rw [ZMod.natCast_zmod_val] at out
    exact out.trans (and_iff_right small).symm
  have edge : x = 16 := by
    rw [←ZMod.natCast_zmod_val x]
    exact congrArg (fun k : Nat=>(k:I)) (by omega : x.val=16)
  simp [edge,((hgap 16).mpr rfl).1]
  decide

theorem translate_disjoint {A B : Finset I} {s d : I}
    (h : Disjoint (shift A s) B) : Disjoint (shift (shift A d) s) (shift B d) := by
  rw [shift_add, add_comm d s, ←shift_add]
  exact disjoint_shift h d

theorem upper_pair {A B : Finset I} (ha : Disjoint A (shift A 1))
    (hb : Disjoint B (shift B 1))
    (plus : Disjoint (shift A 2) B) (minus : Disjoint (shift A (-2)) B) :
    A.card+B.card≤15 := by
  by_contra h
  have a := card_independent ha
  have b := card_independent hb
  obtain ⟨d,hd⟩ := classify A ha (by omega)
  have p := translate_disjoint (d:=d) plus
  have q := translate_disjoint (d:=d) minus
  rw [hd] at p q
  have le : shift B d ⊆ oppositeMax := by
    intro x hx
    rw [oppositeMax,mem_compl,mem_union]
    exact fun y=>y.elim (fun h=>(disjoint_left.mp p h) hx)
      (fun h=>(disjoint_left.mp q h) hx)
  have cap := card_le_card le
  rw [shift_card,cardinalities.2.1] at cap
  omega

theorem normalize_high {A B : Finset I} (ha : Disjoint A (shift A 1))
    (hb : Disjoint B (shift B 1))
    (plus : Disjoint (shift A 2) B) (minus : Disjoint (shift A (-2)) B)
    (mass : A.card+B.card=15) :
    (∃ d : I, shift A d = maximumIndependent ∧ shift B d = oppositeMax) ∨
    (∃ d : I, shift B d = maximumIndependent ∧ shift A d = oppositeMax) := by
  have normalize : ∀ P Q : Finset I,
      Disjoint P (shift P 1) → P.card=8 → Q.card=7 →
      Disjoint (shift P 2) Q → Disjoint (shift P (-2)) Q →
      ∃ d : I, shift P d = maximumIndependent ∧ shift Q d = oppositeMax := by
    intro P Q hi cp cq plus minus
    obtain ⟨d,hd⟩ := classify P hi cp
    have p := translate_disjoint (d:=d) plus
    have q := translate_disjoint (d:=d) minus
    rw [hd] at p q
    have le : shift Q d ⊆ oppositeMax := by
      intro x hx
      rw [oppositeMax,mem_compl,mem_union]
      exact fun y=>y.elim (fun h=>(disjoint_left.mp p h) hx)
        (fun h=>(disjoint_left.mp q h) hx)
    refine ⟨d,hd,eq_of_subset_of_card_le le ?_⟩
    rw [shift_card,cardinalities.2.1,cq]
  have a := card_independent ha
  have b := card_independent hb
  by_cases a30 : A.card=8
  · exact Or.inl (normalize A B ha a30 (by omega) plus minus)
  right
  have p := (translate_disjoint (d:=(2:I)) minus).symm
  have q := (translate_disjoint (d:=(-2:I)) plus).symm
  rw [shift_add,show (2:I)+(-2)=0 by decide,shift_zero] at p
  rw [shift_add,show (-2:I)+2=0 by decide,shift_zero] at q
  exact normalize B A hb (by omega) (by omega) p q

def nearGap : Finset I := {13,14,15}

set_option maxRecDepth 2048 in
theorem computed_partition :
    Disjoint nearGap (exchangeable maximumIndependent oppositeMax) ∧ nearGap.card=3 := by
  decide

theorem high_sum_cap {deg : I→Nat}
    (general : ∀ i, deg (i+1)+deg (i+2)≤19)
    (cheap : ∀ i ∈ exchangeable maximumIndependent oppositeMax, deg (i+1)+deg (i+2)≤17)
    (improved : ∀ i ∈ nearGap, deg (i+1)+deg (i+2)≤18) :
    2*((∑ i, deg i)+17)≤330 := by
  classical
  let S := exchangeable maximumIndependent oppositeMax
  let T := nearGap
  let f : I→Nat := fun i=>deg (i+1)+deg (i+2)
  have low : ∑ i ∈ S, f i ≤ S.card * 17 := by
    calc
      ∑ i ∈ S, f i ≤ ∑ _ ∈ S, 17 := sum_le_sum cheap
      _ = _ := sum_const_nat (fun _ _=>rfl)
  have med : ∑ i ∈ T, f i ≤ T.card * 18 := by
    calc
      ∑ i ∈ T, f i ≤ ∑ _ ∈ T, 18 := sum_le_sum improved
      _ = _ := sum_const_nat (fun _ _=>rfl)
  have high : ∑ i ∈ (S∪T)ᶜ, f i ≤ (17-(S∪T).card)*19 := by
    calc
      ∑ i ∈ (S∪T)ᶜ, f i ≤ ∑ _ ∈ (S∪T)ᶜ, 19 := sum_le_sum (fun i _=>general i)
      _ = _ := by rw [sum_const_nat (fun _ _=>rfl),card_compl,ZMod.card]
  have disj : Disjoint S T := computed_partition.1.symm
  rw [card_union_of_disjoint disj] at high
  have p := sum_sdiff (f:=f) (subset_univ (S∪T))
  change (∑ i ∈ (S∪T)ᶜ, f i) + (∑ i ∈ S∪T, f i) = _ at p
  rw [sum_union disj] at p
  have shift1 := Equiv.sum_comp (Equiv.addRight (1:I)) deg
  have shift2 := Equiv.sum_comp (Equiv.addRight (2:I)) deg
  have total : ∑ i, f i = 2*∑ i, deg i := by
    dsimp only [f]
    rw [sum_add_distrib]
    change (∑ i, deg (i+1)) + (∑ i, deg (i+2)) = _
    change (∑ i, deg (i+1)) = _ at shift1
    change (∑ i, deg (i+2)) = _ at shift2
    rw [shift1,shift2]
    omega
  rw [total] at p
  have cs : S.card=12 := cardinalities.2.2
  have ct : T.card=3 := computed_partition.2
  rw [cs] at low
  rw [ct] at med
  rw [cs,ct] at high
  omega

#print axioms upper_pair
#print axioms normalize_high
#print axioms high_sum_cap

end Erdos556External.TeamC18PairCount


/-! Private Erdős #556 collaboration under Christian Hissibini.
A physical Hamiltonian rim by inserting the adjacent exterior pair. -/
namespace Erdos556External.TeamC18Insert

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add cycleRotation_injective)
open ExteriorBlockReduction (ContainsExact)
set_option autoImplicit false

def labels (G : Graph 19) (R : Rim G 17) (i : Fin 17) (a b : Fin 19)
    (j : Fin 19) : Fin 19 :=
  if j.val<17 then R.vertices (cycleStep (cycleStep i 1) j.val)
  else if j.val=17 then a else b

theorem insert (G : Graph 19) (R : Rim G 17) (i : Fin 17) (a b : Fin 19)
    (different : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b)
    (left : (relation G).Adj (R.vertices i) a)
    (right : (relation G).Adj b (R.vertices (cycleStep i 1))) :
    ∃ W : Rim G 19, ∀ j,W.vertices j=labels G R i a b j := by
  let f := labels G R i a b
  let pivot := cycleStep i 1
  have old_ne_a (j : Fin 17) : R.vertices j≠a := fun e=>ao ⟨j,e⟩
  have old_ne_b (j : Fin 17) : R.vertices j≠b := fun e=>bo ⟨j,e⟩
  have inj : Function.Injective f := by
    intro x y same
    have hx := x.isLt
    have hy := y.isLt
    by_cases x0 : x.val<17 <;> by_cases y0 : y.val<17
    · have eq : R.vertices (cycleStep pivot x.val)=R.vertices (cycleStep pivot y.val) := by
        simpa only [f,labels,x0,y0,ite_true] using same
      have eq' : (⟨x.val,x0⟩ : Fin 17)=⟨y.val,y0⟩ :=
        cycleRotation_injective pivot (R.vertices.injective eq)
      exact Fin.ext (congrArg (fun i : Fin 17=>i.val) eq')
    · by_cases y1 : y.val=17
      · have eq : R.vertices (cycleStep pivot x.val)=a := by
          simpa only [f,labels,x0,y0,y1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_a _ eq).elim
      · have eq : R.vertices (cycleStep pivot x.val)=b := by
          simpa only [f,labels,x0,y0,y1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_b _ eq).elim
    · by_cases x1 : x.val=17
      · have eq : a=R.vertices (cycleStep pivot y.val) := by
          simpa only [f,labels,x0,y0,x1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_a _ eq.symm).elim
      · have eq : b=R.vertices (cycleStep pivot y.val) := by
          simpa only [f,labels,x0,y0,x1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_b _ eq.symm).elim
    by_cases x1 : x.val=17 <;> by_cases y1 : y.val=17
    · exact Fin.ext (by omega)
    · exact (different (by simpa only [f,labels,x0,y0,x1,y1,ite_true,ite_false,Nat.lt_irrefl] using same)).elim
    · exact (different ((by simpa only [f,labels,x0,y0,x1,y1,ite_true,ite_false,Nat.lt_irrefl] using same) :
        b=a).symm).elim
    · exact Fin.ext (by omega)
  have next (j : Fin 19) : (relation G).Adj (f j) (f (cycleStep j 1)) := by
    let k := cycleStep j 1
    have jLt := j.isLt
    have kval : k.val=(j.val+1)%19 := rfl
    by_cases interior : j.val<16
    · have ks : k.val=j.val+1 := by rw [kval,Nat.mod_eq_of_lt (by omega)]
      have kl : k.val<17 := by omega
      have jl : j.val<17 := by omega
      have adj : (relation G).Adj (R.vertices (cycleStep pivot j.val))
          (R.vertices (cycleStep pivot (j.val+1))) := by
        rw [←cycleStep_add]
        exact R.follows _ _ rfl
      change (relation G).Adj (f j) (f k)
      have bound : j.val+1<17 := by omega
      simpa only [f,labels,jl,kl,ite_true,ks,bound] using adj
    by_cases at70 : j.val=16
    · have kl : k.val=17 := by rw [kval,at70]
      have fj : f j=R.vertices i := by
        have jl : j.val<17 := by omega
        dsimp only [f,labels]
        rw [ite_eq_left jl,at70,show cycleStep (cycleStep i 1) 16=cycleStep i 17 from cycleStep_add i 1 16]
        congr 1
        apply Fin.ext
        change (i.val+17)%17=i.val
        rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
      have fk : f k=a := by simp [f,labels,kl]
      change (relation G).Adj (f j) (f k)
      rwa [fj,fk]
    by_cases at71 : j.val=17
    · have kl : k.val=18 := by rw [kval,at71]
      change (relation G).Adj (f j) (f k)
      simpa [f,labels,at71,kl] using ab
    have at72 : j.val=18 := by omega
    have kl : k.val=0 := by rw [kval,at72]
    have zero : cycleStep (cycleStep i 1) 0=cycleStep i 1 := Fin.ext (by
      change (pivot.val+0)%17=pivot.val
      rw [Nat.add_zero,Nat.mod_eq_of_lt pivot.isLt])
    change (relation G).Adj (f j) (f k)
    simpa [f,labels,at72,kl,zero] using right
  exact ⟨⟨⟨f,inj⟩,fun j k step=>by
    have eq : k=cycleStep j 1 := Fin.ext step
    subst k
    exact next j⟩,fun _=>rfl⟩

macro "teamC64DegreeFactSmall18%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BrandtNine name.getId))

theorem rim_degree (G : Graph 19) (W : Rim G 19) (avoid : ¬G.ContainsCycle 18)
    (s : Fin 19) :
    let u := W.vertices (cycleStep s 18)
    let v := W.vertices s
    let weight := (relation G).degreeIn (List.finRange 19) u +
      (relation G).degreeIn (List.finRange 19) v
    weight≤19 ∧
      (19≤weight → (relation G).Adj u (W.vertices (cycleStep s 15)) ∧
        (relation G).Adj v (W.vertices (cycleStep s 3))) := by
  dsimp only
  let K := (relation G).induced W.vertices
  have rim (i : Fin 19) : K.Adj i (cycleStep i 1) := W.follows _ _ rfl
  have no : ¬ContainsExact K 18 := by
    rintro ⟨f,inj,path⟩
    exact avoid ((C12RimSplice.exact_iff G).mp ⟨W.vertices∘f,W.vertices.injective.comp inj,path⟩)
  have weight (i : Fin 19) : K.degreeIn (List.finRange 19) i=
      (relation G).degreeIn (List.finRange 19) (W.vertices i) :=
    (teamC64DegreeFactSmall18% RamseyC9.Graph.degreeIn_spanning_labels) (relation G)
      W.vertices W.vertices.injective i
  have result := (HFSAdjacentChords.adjacent_chords K (by omega) rim no s)
  dsimp only at result
  have zero : cycleStep s 0=s := Fin.ext (by
    change (s.val+0)%19=s.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt s.isLt])
  rw [zero,weight,weight] at result
  exact ⟨result.1,result.2.1⟩

#print axioms insert
#print axioms rim_degree

end Erdos556External.TeamC18Insert



/-! Private Erdős #556 collaboration under Christian Hissibini.
Transport the physical 17-rim and its degrees to the cyclic contact-count module. -/
namespace Erdos556External.TeamC18Contacts

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add)
open TeamC18PairCount
open Finset
open scoped BigOperators
set_option autoImplicit false

def index (j : I) : Fin 17 := ⟨j.val,ZMod.val_lt j⟩

def label (j : Fin 17) : I := (j.val:I)

theorem index_label (j : Fin 17) : index (label j)=j := by
  apply Fin.ext
  change (↑j.val:I).val=j.val
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt]

theorem label_index (j : I) : label (index j)=j := ZMod.natCast_zmod_val j

def coords : I ≃ Fin 17 := ⟨index,label,label_index,index_label⟩

theorem index_step (j : I) (k : Nat) : cycleStep (index j) k=index (j+k) := by
  apply Fin.ext
  change (j.val+k)%17=(j+(k:I)).val
  rw [ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]

noncomputable def contacts (G : Graph 19) (R : Rim G 17) (a : Fin 19) : Finset I := by
  classical
  exact univ.filter fun i=>(relation G).Adj a (R.vertices (index i))

theorem touches {G : Graph 19} {R : Rim G 17} {a : Fin 19} {i : I} :
    i ∈ contacts G R a ↔ (relation G).Adj a (R.vertices (index i)) := by
  classical
  simp [contacts]

macro "teamC64OutsideFactSmall18%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13HamiltonianOutsidePair name.getId))

theorem corresponding (G : Graph 19) (R : Rim G 17) (a : Fin 19) :
    contacts G R a =
      ((teamC64OutsideFactSmall18% Erdos556External.C13HamiltonianOutsidePair.touches) G R a).map
        coords.symm.toEmbedding := by
  classical
  ext j
  rw [touches,mem_map]
  constructor
  · intro h
    refine ⟨index j,?_,label_index j⟩
    exact (teamC64OutsideFactSmall18% Erdos556External.C13HamiltonianOutsidePair.contact).mpr h
  rintro ⟨i,h,e⟩
  change label i=j at e
  rw [←e,index_label]
  exact (teamC64OutsideFactSmall18% Erdos556External.C13HamiltonianOutsidePair.contact).mp h

theorem separated (G : Graph 19) (R : Rim G 17) (a : Fin 19)
    (off : a∉Set.range R.vertices) (avoid : ¬G.ContainsCycle 18) :
    Disjoint (contacts G R a) (shift (contacts G R a) 1) := by
  rw [disjoint_left]
  intro i atI prev
  have h := (teamC64OutsideFactSmall18% Erdos556External.C13HamiltonianOutsidePair.noNext)
    G R (by decide) a off avoid
  let j := i-1
  have atJ : j∈contacts G R a := shifted.mp prev
  have p : cycleStep (index j) 1=index i := by
    rw [index_step]
    change index ((i-1)+1)=index i
    rw [sub_add_cancel]
  have jContact := (teamC64OutsideFactSmall18% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp atJ)
  have iContact := (teamC64OutsideFactSmall18% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp atI)
  exact h _ jContact (p.symm ▸ iContact)

theorem cross (G : Graph 19) (R : Rim G 17) (a b : Fin 19)
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) (avoid : ¬G.ContainsCycle 18) :
    Disjoint (shift (contacts G R a) 2) (contacts G R b) := by
  rw [disjoint_left]
  intro i fromA fromB
  have h := (teamC64OutsideFactSmall18% Erdos556External.C13HamiltonianOutsidePair.noTwo)
    G R (by decide) a b diff ao bo ab avoid
  let j := i-2
  have atJ : j∈contacts G R a := shifted.mp fromA
  have p : cycleStep (index j) 2=index i := by
    rw [index_step]
    change index ((i-2)+2)=index i
    rw [sub_add_cancel]
  have jContact := (teamC64OutsideFactSmall18% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp atJ)
  have iContact := (teamC64OutsideFactSmall18% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp fromB)
  exact h _ jContact (p.symm ▸ iContact)

noncomputable def deg (G : Graph 19) (x : Fin 19) : Nat :=
  (relation G).degreeIn (List.finRange 19) x

noncomputable def rimDeg (G : Graph 19) (R : Rim G 17) (i : I) : Nat :=
  deg G (R.vertices (index i))

theorem weight_eq (G : Graph 19) (R : Rim G 17) (a b : Fin 19)
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) :
    TeamC18Swap.pairWeight G a b=(contacts G R a).card+(contacts G R b).card+2 := by
  classical
  let H := relation G
  have all := (teamC64OutsideFactSmall18% Erdos556External.C13HamiltonianOutsidePair.range_plus_two)
    G R (by decide) a b diff ao bo
  have payment (x : Fin 19) (p : H.degreeIn [a,b] x=1) :
    deg G x=(contacts G R x).card+1 := by
    have list := all.countP_eq (fun z=>decide (H.Adj x z))
    change deg G x=H.degreeIn ([a,b]++(List.finRange 17).map R.vertices) x at list
    rw [list,H.degreeIn_append,p]
    change 1+(relation G).degreeIn ((List.finRange 17).map R.vertices) x=_
    rw [(teamC64OutsideFactSmall18% Erdos556External.C13HamiltonianOutsidePair.degree) G R x,
      corresponding,card_map,Nat.add_comm]
  have pa := payment a (by simp [RamseyC9.Graph.degreeIn, H.loopless a, show H.Adj a b from ab])
  have pb := payment b (by simp [RamseyC9.Graph.degreeIn, H.loopless b,
    show H.Adj b a from H.symmetric ab])
  change deg G a+deg G b=_
  omega

theorem edge_sum (G : Graph 19) (R : Rim G 17) (a b : Fin 19)
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices) :
    2*G.edgeCount = (∑ i, rimDeg G R i) + TeamC18Swap.pairWeight G a b := by
  classical
  let H := relation G
  have all := (teamC64OutsideFactSmall18% Erdos556External.C13HamiltonianOutsidePair.range_plus_two)
    G R (by decide) a b diff ao bo
  have sum := (all.map (deg G)).sum_eq
  rw [List.map_append,List.sum_append,List.map_map] at sum
  have handshake := H.degree_sum (List.finRange 19)
  rw [H.edgeCountIn_finRange] at handshake
  change ((List.finRange 19).map (deg G)).sum=2*H.edgeCount at handshake
  rw [show H.edgeCount=G.edgeCount from edge_count G] at handshake
  have fin : ((List.finRange 17).map (deg G ∘ R.vertices)).sum =
      ∑ i : Fin 17, (deg G ∘ R.vertices) i := by
    rw [sum_list_map_count]
    have cover : (List.finRange 17).toFinset=univ := by ext i;simp
    have one (i : Fin 17) : List.count i (List.finRange 17)=1 :=
      List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange _)
    simp [cover,one]
  have zz := coords.sum_comp (deg G ∘ R.vertices)
  change (∑ i, rimDeg G R i)=_ at zz
  rw [handshake,fin,←zz] at sum
  change 2*G.edgeCount=deg G a+deg G b+0+(∑ i, rimDeg G R i) at sum
  change 2*G.edgeCount=(_ : Nat)+ (deg G a+deg G b)
  omega

theorem cheap (G : Graph 19) (P : C13HamiltonianPredecessors.Two G)
    (maximal : TeamC18Swap.Maximal G P) (i : I)
    (exchange : i∈exchangeable (contacts G P.retained P.first) (contacts G P.retained P.second)) :
    rimDeg G P.retained (i+1)+rimDeg G P.retained (i+2)≤
      TeamC18Swap.pairWeight G P.first P.second := by
  have eq1 : cycleStep (index i) 1=index (i+1) := index_step i 1
  have eq2 : cycleStep (index i) 2=index (i+2) := index_step i 2
  have eq3 : cycleStep (index i) 3=index (i+3) := index_step i 3
  have contact3 (x : Fin 19) : i∈shift (contacts G P.retained x) (-3) →
      (relation G).Adj x (P.retained.vertices (cycleStep (index i) 3)) := by
    intro h
    rw [eq3]
    apply touches.mp
    simpa only [sub_neg_eq_add] using shifted.mp h
  have go (x y : Fin 19) (d : x≠y) (xo : x∉Set.range P.retained.vertices)
      (yo : y∉Set.range P.retained.vertices) (xy : (relation G).Adj x y)
      (onx : i∈contacts G P.retained x) (ony : i∈shift (contacts G P.retained y) (-3)) :=
    TeamC18Swap.maximal_swap G P maximal (index i) x y d xo yo xy
      ((relation G).symmetric (touches.mp onx)) (contact3 y ony)
  rw [exchangeable,mem_union,mem_inter,mem_inter] at exchange
  rcases exchange with h|h
  · have o := go P.first P.second P.different P.freshFirst P.freshSecond P.edge h.1 h.2
    rw [eq1,eq2] at o
    exact o
  have o := go P.second P.first P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) h.1 h.2
  rw [eq1,eq2] at o
  exact o

#print axioms edge_sum
#print axioms weight_eq
#print axioms cheap

end Erdos556External.TeamC18Contacts



/-! Private Erdős #556 collaboration under Christian Hissibini.
The actual Hamiltonian insertions in the order-19 boundary argument. -/
namespace Erdos556External.TeamC18InsertBounds

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open TeamC18PairCount TeamC18Contacts TeamC18Insert
open Finset
set_option autoImplicit false

theorem intersection_lower {A B : Finset I}
    (ha : Disjoint A (shift A 1)) (ab : Disjoint (shift A 2) B) :
    2*A.card+B.card≤17+(shift A 1∩B).card := by
  have p := disjoint_shift ha 1
  rw [shift_add,show (1:I)+1=2 by decide] at p
  have cover : shift A 1∪B ⊆ (shift A 2)ᶜ := by
    intro j h
    rw [mem_union] at h
    rw [mem_compl]
    exact fun bad=>h.elim (fun good=>(disjoint_left.mp p good) bad)
      (fun good=>(disjoint_left.mp ab bad) good)
  have lower := card_le_card cover
  have mass := card_union_add_card_inter (shift A 1) B
  rw [card_compl,ZMod.card,shift_card] at lower
  rw [shift_card] at mass
  have := card_independent ha
  omega

theorem with_slot (G : Graph 19) (R : Rim G 17) {a b : Fin 19} {j : I}
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b)
    (starts : j∈contacts G R a) (ends : j+1∈contacts G R b) :
    ∃ W : Rim G 19, ∀ k,W.vertices k=labels G R (index j) a b k := by
  apply insert G R (index j) a b diff ao bo ab
  · exact (relation G).symmetric (touches.mp starts)
  rw [show cycleStep (index j) 1=index (j+1) from index_step j 1]
  exact touches.mp ends

theorem interior_label (G : Graph 19) (R : Rim G 17) (j : I) (a b : Fin 19)
    (k : Fin 19) (h : k.val<17) :
    labels G R (index j) a b k=R.vertices (index (j+1+(k.val:I))) := by
  unfold labels
  rw [ite_eq_left h,show cycleStep (index j) 1=index (j+1) from index_step j 1,
    index_step]

theorem same_edge (G : Graph 19) (R : Rim G 17) (avoid : ¬G.ContainsCycle 18)
    {a b : Fin 19} (W : Rim G 19) (i j : I)
    (hw : ∀ k,W.vertices k=labels G R (index j) a b k) (gap : i+1≠j) :
    rimDeg G R (i+1)+rimDeg G R (i+2)≤19 := by
  let r : I := i+1-(j+1)
  let k : Nat := r.val
  have rk : (k:I)=r := ZMod.natCast_zmod_val r
  have room : k<16 := by
    have l := ZMod.val_lt r
    by_contra! h
    have eq : k=16 := by change k<17 at l;omega
    have h1 : r=-1 := by rw [←rk,eq];decide
    apply gap
    have h2 := (sub_eq_iff_eq_add.mp h1)
    change i+1 = -1+(j+1) at h2
    rwa [add_comm j 1,←add_assoc,neg_add_cancel,zero_add] at h2
  let s : Fin 19 := ⟨k+1,by omega⟩
  let p : Fin 19 := ⟨k,by omega⟩
  have sp : cycleStep s 18=p := by
    apply Fin.ext
    change (k+1+18)%19=k
    omega
  have ar : j+1+(k:I)=i+1 := by
    rw [rk,add_comm,sub_add_cancel]
  have br : j+1+(s.val:I)=i+2 := by
    change j+1+((k+1:Nat):I)=i+2
    rw [Nat.cast_add,Nat.cast_one,←add_assoc,ar,add_assoc,show (1:I)+1=2 by decide]
  have hp : W.vertices p = R.vertices (index (i+1)) := by
    rw [hw,interior_label _ _ _ _ _ _ (by change k<17;omega)]
    change R.vertices (index (j+1+(k:I)))=_
    rw [ar]
  have hs : W.vertices s = R.vertices (index (i+2)) := by
    rw [hw,interior_label _ _ _ _ _ _ (by change k+1<17;omega),br]
  obtain ⟨cap,_⟩ := rim_degree G W avoid s
  rw [sp,hp,hs] at cap
  exact cap

theorem general (G : Graph 19) (P : C13HamiltonianPredecessors.Two G)
    (avoid : ¬G.ContainsCycle 18) (i : I) :
    rimDeg G P.retained (i+1)+rimDeg G P.retained (i+2)≤19 := by
  classical
  let A := contacts G P.retained P.first
  let B := contacts G P.retained P.second
  have ha : Disjoint A (shift A 1) := separated G P.retained P.first P.freshFirst avoid
  have hb : Disjoint B (shift B 1) := separated G P.retained P.second P.freshSecond avoid
  have ab : Disjoint (shift A 2) B :=
    cross G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge avoid
  have n := intersection_lower ha ab
  have wa := (weight_eq G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge)
  change TeamC18Swap.pairWeight G P.first P.second=A.card+B.card+2 at wa
  have p := P.lower
  change 19-3≤TeamC18Swap.pairWeight G P.first P.second at p
  have ca := card_independent ha
  have cb := card_independent hb
  let J := shift A 1∩B
  change 2*A.card+B.card≤17+J.card at n
  have some : ∃ m∈J, m≠i+2 := by
    by_contra! all
    have sub : J⊆{i+2} := fun m hm=>mem_singleton.mpr (all m hm)
    have upper := card_le_card sub
    rw [card_singleton] at upper
    omega
  obtain ⟨m,two,distinct⟩ := some
  have both := mem_inter.mp two
  obtain ⟨W,hw⟩ := with_slot G P.retained P.different P.freshFirst P.freshSecond
    P.edge (shifted.mp both.1) (by simpa using both.2)
  have gap : i+1≠m-1 := by
    intro equ
    have h : m=(i+1)+1 := sub_eq_iff_eq_add.mp equ.symm
    rw [add_assoc,show (1:I)+1=2 by decide] at h
    exact distinct h
  exact same_edge G P.retained avoid W i (m-1) hw gap

#print axioms general

end Erdos556External.TeamC18InsertBounds



/-! Private Erdős #556 collaboration under Christian Hissibini.
Close the odd Hamiltonian boundary from the order-19 contact profiles. -/
namespace Erdos556External.TeamC18Base

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open TeamC18PairCount TeamC18Contacts TeamC18Insert TeamC18InsertBounds
open Finset
open scoped BigOperators
set_option autoImplicit false

private theorem exceptional_slots :
    (0:I)∈maximumIndependent ∧ (1:I)∈oppositeMax ∧
    (13:I)∈oppositeMax ∧ (14:I)∈maximumIndependent ∧
    (15:I)∉maximumIndependent ∧ (16:I)∉maximumIndependent ∧
    (16:I)∉oppositeMax := by decide

private theorem translate_add (i j d : I) : (i-d)+j=(i+j)-d := by
  rw [sub_eq_add_neg,sub_eq_add_neg,add_right_comm]

private theorem placed (G : Graph 19) (R : Rim G 17) (d u : I) (a b : Fin 19)
    {W : Rim G 19} (hw : ∀ k,W.vertices k=labels G R (index (u-d)) a b k)
    (k : Fin 19) (h : k.val<17) :
    W.vertices k=R.vertices (index ((u+1+(k.val:I))-d)) := by
  rw [hw,interior_label G R (u-d) a b k h,translate_add,translate_add]

private theorem gaps (G : Graph 19) (P : C13HamiltonianPredecessors.Two G)
    (avoid : ¬G.ContainsCycle 18) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (i : I) (member : i∈nearGap) :
    rimDeg G P.retained ((i+1)-d)+rimDeg G P.retained ((i+2)-d) ≤18 := by
  let R := P.retained
  let a := P.first
  let b := P.second
  have translateA (x : I) : x∈maximumIndependent ↔ x-d∈contacts G R a := by
    rw [←aShape,shifted]
  have translateB (x : I) : x∈oppositeMax ↔ x-d∈contacts G R b := by
    rw [←bShape,shifted]
  have before : (0:I)-d∈contacts G R a := (translateA _).mp exceptional_slots.1
  have after : ((0:I)-d)+1∈contacts G R b := by
    rw [translate_add,zero_add]
    exact (translateB _).mp exceptional_slots.2.1
  obtain ⟨U,hu⟩ := with_slot G R P.different P.freshFirst P.freshSecond P.edge before after
  have before' : (13:I)-d∈contacts G R b := (translateB _).mp exceptional_slots.2.2.1
  have after' : ((13:I)-d)+1∈contacts G R a := by
    rw [translate_add,show (13:I)+1=14 by decide]
    exact (translateA _).mp exceptional_slots.2.2.2.1
  obtain ⟨V,hv⟩ := with_slot G R P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) before' after'
  have uAt34 := placed G R d 0 a b hu (13:Fin 19) (by decide)
  have uAt35 := placed G R d 0 a b hu (14:Fin 19) (by decide)
  have uAt36 := placed G R d 0 a b hu (15:Fin 19) (by decide)
  have vAt36 := placed G R d 13 b a hv (2:Fin 19) (by decide)
  have vAtZero := placed G R d 13 b a hv (3:Fin 19) (by decide)
  change U.vertices 13=R.vertices (index ((14:I)-d)) at uAt34
  change U.vertices 14=R.vertices (index ((15:I)-d)) at uAt35
  change U.vertices 15=R.vertices (index ((16:I)-d)) at uAt36
  change V.vertices 2=R.vertices (index ((16:I)-d)) at vAt36
  change V.vertices 3=R.vertices (index ((0:I)-d)) at vAtZero
  have uFirst : U.vertices 17=a := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(17:Fin 19).val<17) |>.trans (ite_eq_left rfl)
  have uSecond : U.vertices 18=b := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(18:Fin 19).val<17) |>.trans (ite_eq_right (by decide))
  have vSecond : V.vertices 18=a := by
    rw [hv]
    exact ite_eq_right (by decide : ¬(18:Fin 19).val<17) |>.trans (ite_eq_right (by decide))
  have absentA35 : ¬(relation G).Adj (R.vertices (index ((15:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.1 ((translateA 15).mpr (touches.mpr ((relation G).symmetric e)))
  have absentA36 : ¬(relation G).Adj (R.vertices (index ((16:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.2.1 ((translateA 16).mpr (touches.mpr ((relation G).symmetric e)))
  have absentB36 : ¬(relation G).Adj (R.vertices (index ((16:I)-d))) b :=
    fun e=>exceptional_slots.2.2.2.2.2.2 ((translateB 16).mpr (touches.mpr ((relation G).symmetric e)))
  simp only [nearGap,mem_insert,mem_singleton] at member
  rcases member with rfl|rfl|rfl
  · have p := (rim_degree G U avoid 14).2
    change (19≤deg G (U.vertices 13)+deg G (U.vertices 14) → _ ∧
      (relation G).Adj (U.vertices 14) (U.vertices 17)) at p
    rw [uAt34,uAt35,uFirst] at p
    change deg G (R.vertices (index ((14:I)-d)))+deg G (R.vertices (index ((15:I)-d)))≤18
    by_contra! h
    exact absentA35 (p h).2
  · have p := (rim_degree G U avoid 15).2
    change (19≤deg G (U.vertices 14)+deg G (U.vertices 15) → _ ∧
      (relation G).Adj (U.vertices 15) (U.vertices 18)) at p
    rw [uAt35,uAt36,uSecond] at p
    change deg G (R.vertices (index ((15:I)-d)))+deg G (R.vertices (index ((16:I)-d)))≤18
    by_contra! h
    exact absentB36 (p h).2
  have p := (rim_degree G V avoid 3).2
  change (19≤deg G (V.vertices 2)+deg G (V.vertices 3) →
    (relation G).Adj (V.vertices 2) (V.vertices 18) ∧ _) at p
  rw [vAt36,vAtZero,vSecond] at p
  change deg G (R.vertices (index ((16:I)-d)))+deg G (R.vertices (index ((0:I)-d)))≤18
  by_contra! h
  exact absentA36 (p h).1

private theorem high (G : Graph 19) (P : C13HamiltonianPredecessors.Two G)
    (best : TeamC18Swap.Maximal G P) (avoid : ¬G.ContainsCycle 18) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (weight : TeamC18Swap.pairWeight G P.first P.second=17) :
    4*G.edgeCount≤330 := by
  let R := P.retained
  let A := contacts G R P.first
  let B := contacts G R P.second
  let D (i : I) := rimDeg G R (i-d)
  have cap (i : I) : D (i+1)+D (i+2)≤19 := by
    dsimp only [D]
    rw [←translate_add,←translate_add]
    exact general G P avoid (i-d)
  have pay (i : I) (hi : i∈exchangeable maximumIndependent oppositeMax) :
      D (i+1)+D (i+2)≤17 := by
    have h : i-d∈exchangeable A B := by
      rw [←aShape,←bShape,exchangeable,mem_union,mem_inter,mem_inter,
        shifted,shifted,shifted,shifted] at hi
      simpa only [exchangeable,mem_union,mem_inter,shifted,sub_sub,
        add_comm d (-3)] using hi
    dsimp only [D]
    rw [←translate_add,←translate_add]
    simpa only [weight] using cheap G P best (i-d) h
  have capD := high_sum_cap (deg:=D) cap pay (gaps G P avoid d aShape bShape)
  have trans : (∑ i, D i) = ∑ i, rimDeg G R i := by
    have eq : (∑ i, rimDeg G R (i+(-d))) = ∑ i, rimDeg G R i :=
      Equiv.sum_comp (Equiv.addRight (-d)) (rimDeg G R)
    simpa only [D,sub_eq_add_neg] using eq
  rw [trans] at capD
  have edges := edge_sum G R P.first P.second P.different P.freshFirst P.freshSecond
  rw [weight] at edges
  omega

private def reverse {G : Graph 19} (P : C13HamiltonianPredecessors.Two G) :
    C13HamiltonianPredecessors.Two G :=
  ⟨P.retained,P.second,P.first,P.different.symm,(relation G).symmetric P.edge,
    P.freshSecond,P.freshFirst,by rw [Nat.add_comm];exact P.lower⟩

private theorem reversed_best {G : Graph 19} {P : C13HamiltonianPredecessors.Two G}
    (best : TeamC18Swap.Maximal G P) : TeamC18Swap.Maximal G (reverse P) := by
  intro Q
  have base := best Q
  unfold TeamC18Swap.pairWeight at base ⊢
  dsimp only [reverse]
  rw [Nat.add_comm ((relation G).degreeIn (List.finRange 19) P.second)]
  exact base

theorem base : TeamC18Hamiltonian.Base19 := by
  intro G _ dense hamiltonian
  by_contra avoid
  obtain ⟨P,best⟩ := TeamC18Swap.recruit_maximal G hamiltonian avoid dense
  let A := contacts G P.retained P.first
  let B := contacts G P.retained P.second
  have ha : Disjoint A (shift A 1) := separated G P.retained P.first P.freshFirst avoid
  have hb : Disjoint B (shift B 1) := separated G P.retained P.second P.freshSecond avoid
  have ab : Disjoint (shift A 2) B :=
    cross G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge avoid
  have ba : Disjoint (shift B 2) A :=
    cross G P.retained P.second P.first P.different.symm P.freshSecond P.freshFirst
      ((relation G).symmetric P.edge) avoid
  have abs : Disjoint (shift A (-2)) B := by
    have p := (translate_disjoint (d:=(-2:I)) ba).symm
    rw [shift_add,show (-2:I)+2=0 by decide,shift_zero] at p
    exact p
  have bound := upper_pair ha hb ab abs
  have credit : TeamC18Swap.pairWeight G P.first P.second=A.card+B.card+2 :=
    weight_eq G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge
  have w := P.lower
  change 19-3≤TeamC18Swap.pairWeight G P.first P.second at w
  by_cases small : A.card+B.card=14
  · have weight : TeamC18Swap.pairWeight G P.first P.second=16 := by omega
    have low := low_sum_cap (deg:=rimDeg G P.retained) ha hb ab ba small
      (general G P avoid) (fun i h=>by simpa only [weight] using cheap G P best i h)
    have edges := edge_sum G P.retained P.first P.second P.different P.freshFirst P.freshSecond
    rw [weight] at edges
    omega
  have weight : TeamC18Swap.pairWeight G P.first P.second=17 := by omega
  rcases normalize_high ha hb ab abs (by omega) with ⟨d,pa,pb⟩|⟨d,pb,pa⟩
  · have e := high G P best avoid d pa pb weight
    omega
  have wt : TeamC18Swap.pairWeight G (reverse P).first (reverse P).second=17 := by
    simpa only [TeamC18Swap.pairWeight,reverse,Nat.add_comm] using weight
  have e := high G (reverse P) (reversed_best best) avoid d pb pa wt
  omega

#print axioms base
end Erdos556External.TeamC18Base


/-! Exceptional starting bounds for the C18 exterior-block induction. -/
namespace Erdos556External.TeamC18Seeds

open RamseyC9 ExteriorBlockReduction TeamC18SeedPrelude
set_option autoImplicit false

theorem contains {n : Nat} (G : Graph n) (limit : n≤35)
    (dense : NearQuarter 0 G) (edgeMinimum : 17*(n-1)<2*G.edgeCount) :
    ContainsExact G 18 := by
  by_contra absent
  have long := long_cycle G edgeMinimum
  have over : G.HasCycleAtLeast 19 := by
    obtain ⟨c,bound,cycle,distinct,rim⟩ := long
    by_cases exactLength : c=18
    · subst c
      exact (absent ⟨cycle,distinct,rim⟩).elim
    exact ⟨c,by omega,cycle,distinct,rim⟩
  obtain ⟨s,labels,inj,sizeLow,sizeHigh,remaining,terminal⟩ :=
    exists_terminal_induced G (by decide) dense over
  apply absent
  apply exact_cycle_of_induced G labels inj
  by_cases split : BoolBipartite (G.induced labels)
  · apply TeamC18Bipartite.bipartite (G.induced labels) sizeLow remaining split
    rcases terminal with spanning | ⟨_,cycle⟩
    · obtain ⟨vertices,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,vertices,distinct,rim⟩
    · exact cycle
  · exact TeamC18Hamiltonian.hamiltonian TeamC18Base.base (G.induced labels)
      sizeLow (sizeHigh.trans limit) remaining split
      (terminal.resolve_right (fun alternative => split alternative.1))

theorem order34 (G : Graph 34) (absent : ¬ContainsExact G 18) : G.edgeCount≤280 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

theorem order35 (G : Graph 35) (absent : ¬ContainsExact G 18) : G.edgeCount≤290 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

#check order34
#check order35
#print axioms order34
#print axioms order35

end Erdos556External.TeamC18Seeds


/-! Circumference bound for the two exceptional orders of C16. -/
namespace Erdos556External.TeamC16SeedPrelude

open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

export TeamC36SeedPrelude (NearQuarter BoolBipartite exists_terminal_induced)

private theorem small_block {s : Nat} (B : Graph s) (small : s ≤ 15) :
    2 * B.edgeCount ≤ 15 * (s - 1) := by
  have sum := B.degree_sum (List.finRange s)
  rw [B.edgeCountIn_finRange] at sum
  have sumBound : ∀ names : List (Fin s),
      (names.map (B.degreeIn (List.finRange s))).sum ≤ names.length * (s - 1) := by
    intro names
    induction names with
    | nil => simp
    | cons v tail ih =>
      have member : v ∈ List.finRange s := by simp
      have deg := B.degreeIn_le_pred_length member
      rw [List.length_finRange] at deg
      simpa only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul, Nat.add_comm]
        using Nat.add_le_add ih deg
  have bounded := sumBound (List.finRange s)
  rw [List.length_finRange] at bounded
  exact (show 2 * B.edgeCount ≤ s * (s - 1) by omega).trans
    (Nat.mul_le_mul_right (s - 1) small)

theorem connected_block_bound {s : Nat} (B : Graph s) (connected : B.IsTwoConnected)
    (avoidLong : ¬ B.HasCycleAtLeast 16) : 2 * B.edgeCount ≤ 15 * (s - 1) := by
  by_cases small : s ≤ 15
  · exact small_block B small
  · have large : 16 ≤ s := by omega
    have cap := KopylovEven.kopylov_even (m := 8) B (by decide) large connected avoidLong
    have first : Nat.choose 9 2 = 36 := by decide
    have second : Nat.choose 14 2 = 91 := by decide
    rw [first, second, show s - 8 - 1 = s - 9 by omega,
      show s - 2 * 8 + 2 = s - 14 by omega] at cap
    change B.edgeCount ≤ max (36 + 7 * (s - 9)) (91 + 2 * (s - 14)) at cap
    by_cases ordering : 36 + 7 * (s - 9) ≤ 91 + 2 * (s - 14)
    · rw [max_eq_right ordering] at cap
      omega
    · rw [max_eq_left (by omega)] at cap
      omega

theorem long_cycle {n : Nat} (G : Graph n)
    (dense : 15 * (n - 1) < 2 * G.edgeCount) : G.HasCycleAtLeast 16 := by
  by_contra absent
  exact (Nat.not_lt_of_ge (TeamC36SeedPrelude.circumference_bound G (by decide) absent
    (fun _ B => connected_block_bound B))) dense

#print axioms long_cycle
end Erdos556External.TeamC16SeedPrelude





/-! Private Erdős #556 collaboration under Christian Hissibini. Find an
actual 8×8 cut with at most 6 missing edges and close the path of
length 15 on a retained edge. No approximation to the bipartition or
the induced graph enters the proof. -/
namespace Erdos556External.TeamC16Bipartite

open RamseyC9 ExteriorBlockReduction C13BipartiteDefects
open scoped BigOperators
set_option autoImplicit false

private theorem rooted_subset {n k : Nat} (S : Finset (Fin n)) (x : Fin n) (xIn : x∈S)
    (enough : k+1≤S.card) :
    ∃ A : Fin (k+1) ↪ Fin n,A 0=x ∧ (∀ i,A i∈S) := by
  classical
  have count : (S.erase x).card+1=S.card := Finset.card_erase_add_one xIn
  obtain ⟨tail,sub,size⟩ := Finset.exists_subset_card_eq (s:=S.erase x) (n:=k) (by omega)
  have exactly : Fintype.card (↥(tail : Set (Fin n)))=k := (Fintype.card_coe tail).trans size
  let e : Fin k ≃ ↥(tail : Set (Fin n)) :=
    (finCongr exactly.symm).trans (Fintype.equivFin _).symm
  let label : Fin (k+1)→Fin n := Fin.cases x (fun j=>(e j).val)
  have survive (j : Fin k) : (e j).val∈S.erase x := sub (e j).property
  have inject : Function.Injective label := by
    intro u v eq
    induction u using Fin.cases <;> induction v using Fin.cases
    · rfl
    · rename_i j
      have h : x=(e j).val := eq
      exact ((Finset.mem_erase.mp (survive j)).1 h.symm).elim
    · rename_i j
      have h : (e j).val=x := eq
      exact ((Finset.mem_erase.mp (survive j)).1 h).elim
    rename_i i j
    exact congrArg Fin.succ (e.injective (Subtype.ext eq))
  refine ⟨⟨label,inject⟩,rfl,?_⟩
  intro i
  induction i using Fin.cases with
  | zero => exact xIn
  | succ j => exact Finset.mem_of_mem_erase (survive j)

private theorem side_capacity {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ x y,G.Adj x y → part x≠part y) (c : Bool)
    (long : G.HasCycleAtLeast 17) : 8≤(side part c).card := by
  classical
  obtain ⟨len,lower,cycle,injective,rim⟩ := long
  let e (i : Fin 8) : Fin len := ⟨2*i.val,by have := i.isLt;omega⟩
  let o (i : Fin 8) : Fin len := ⟨2*i.val+1,by have := i.isLt;omega⟩
  have pair (i : Fin 8) : G.Adj (cycle (e i)) (cycle (o i)) := by
    have shift : cycleStep (e i) 1=o i := by
      apply Fin.ext
      change (2*i.val+1)%len=2*i.val+1
      exact Nat.mod_eq_of_lt (by have := i.isLt;omega)
    simpa only [shift] using rim (e i)
  let chosen (i : Fin 8) := if part (cycle (e i))=c then e i else o i
  let pick (i : Fin 8) := cycle (chosen i)
  have place (i : Fin 8) : part (pick i)=c := by
    unfold pick chosen
    split
    · assumption
    · rename_i wrong
      have opposite := proper _ _ (pair i)
      cases atEven : part (cycle (e i)) <;>
        cases atOdd : part (cycle (o i)) <;> cases c <;> simp_all
  have oneToOne : Function.Injective pick := by
    intro i j same
    have hit := congrArg Fin.val (injective same)
    unfold chosen at hit
    split at hit <;> split at hit <;> apply Fin.ext <;>
      dsimp only [e,o] at hit <;> omega
  have subset : (Finset.univ.image pick : Finset (Fin n))⊆side part c := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (member part c _).mpr (place i)
  have count := Finset.card_le_card subset
  rwa [Finset.card_image_of_injective _ oneToOne,Finset.card_univ,Fintype.card_fin] at count

private noncomputable def boolean {n : Nat} (G : Graph n) : RamseyC12.Graph n := by
  classical
  refine ⟨fun x y=>decide (G.Adj x y),?_,?_⟩
  · intro x y
    by_cases edge : G.Adj x y
    · simp [edge,G.symmetric edge]
    · have reverse : ¬ G.Adj y x := fun h=>edge (G.symmetric h)
      simp [edge,reverse]
  · intro x
    simp [G.loopless x]

private theorem cycle_of_rectangle {n : Nat} (G : Graph n) (X Y : Finset (Fin n))
    (xCount : X.card=8) (yCount : Y.card=8) (separate : Disjoint X Y)
    (budget : (TeamC72Trim.missing (boolean G).adj X Y).card+2≤8) :
    ContainsExact G 16 := by
  classical
  let H := boolean G
  change (TeamC72Trim.missing H.adj X Y).card+2≤8 at budget
  have present : ∃ x∈X,∃ y∈Y,G.Adj x y := by
    by_contra! none
    have allMissing : TeamC72Trim.missing H.adj X Y = X ×ˢ Y := by
      ext p
      simp only [TeamC72Trim.missing, Finset.mem_filter]
      constructor
      · exact And.left
      · intro cross
        obtain ⟨left,right⟩ := Finset.mem_product.mp cross
        have absent := none p.1 left p.2 right
        exact ⟨cross,by change decide (G.Adj p.1 p.2)=false; exact decide_eq_false absent⟩
    change (TeamC72Trim.missing H.adj X Y).card+2≤8 at budget
    rw [allMissing,Finset.card_product,xCount,yCount] at budget
    omega
  obtain ⟨x,hx,y,hy,edge⟩ := present
  obtain ⟨A,firstA,inX⟩ :=
    rooted_subset
      (k:=7) X x hx (by omega)
  obtain ⟨B,firstB,inY⟩ :=
    rooted_subset
      (k:=7) Y y hy (by omega)
  have outside : Disjoint (Set.range A) (Set.range B) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨i,rfl⟩ ⟨j,same⟩
    exact Finset.disjoint_left.mp separate (inX i) (same ▸ inY j)
  let relabel : (Fin 8 × Fin 8) ↪ (Fin n × Fin n) :=
    ⟨fun xy=>(A xy.1,B xy.2),by
      intro p q hit
      exact Prod.ext (A.injective (congrArg Prod.fst hit)) (B.injective (congrArg Prod.snd hit))⟩
  have included : (C13BrandtPrescribedBipartite.absent H A B).map relabel ⊆
      TeamC72Trim.missing H.adj X Y := by
    intro p hp
    obtain ⟨⟨i,j⟩,missing,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨inX i,inY j⟩,(Finset.mem_filter.mp missing).2⟩
  have enough := Finset.card_le_card included
  rw [Finset.card_map] at enough
  obtain ⟨Q⟩ := C13BrandtPrescribedBipartite.from_zero H A B outside (by omega)
  have start : Q.vertex 0=x := Q.first.trans firstA
  have finish : Q.vertex (Fin.last 15)=y := Q.last.trans firstB
  let path : G.SimplePath 15 x y :=
    ⟨Q.vertex,Q.injective,start,finish,fun i=>of_decide_eq_true (Q.consecutive i)⟩
  exact ⟨path.vertex,path.injective,G.cycle_embedding_of_closed_path path (G.symmetric edge)⟩

theorem bipartite {n : Nat} (G : Graph n) (lower : 17≤n)
    (dense : TeamC16SeedPrelude.NearQuarter 0 G) (split : TeamC16SeedPrelude.BoolBipartite G)
    (long : G.HasCycleAtLeast 17) : ContainsExact G 16 := by
  classical
  obtain ⟨part,proper⟩ := split
  let A := side part false
  let B := side part true
  let H := boolean G
  have counts : (TeamC72Trim.missing H.adj A B).card =
      ∑ x∈A,(defects G part false x).card := by
    unfold TeamC72Trim.missing
    simp only [Finset.card_eq_sum_ones]
    rw [Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [←Finset.sum_filter]
    have row : B.filter (fun y=>H.adj x y=false) = defects G part false x := by
      ext y
      simp [B,H,boolean,defects_spec]
    rw [row]
  have ledger := oriented G part proper false
  change G.edgeCount+(∑ x∈A,(defects G part false x).card)=A.card*B.card at ledger
  rw [←counts] at ledger
  have size : A.card+B.card=n := size_sum part false
  have deficit := TeamC72Trim.deficit (n:=n) (e:=G.edgeCount)
    (by omega) size (by omega) (by simpa [TeamC16SeedPrelude.NearQuarter] using dense)
  have left : 8≤A.card := side_capacity G part proper false long
  have right : 8≤B.card := side_capacity G part proper true long
  obtain ⟨X,subX,Y,subY,xCount,yCount,window⟩ :=
    TeamC72Trim.trim H.adj A B 8 (by decide) left right (by omega)
  have disjoint : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro v hx hy
    exact Bool.false_ne_true (((member part false _).mp (subX hx)).symm.trans
      ((member part true _).mp (subY hy)))
  exact cycle_of_rectangle G X Y xCount yCount disjoint window

#print axioms bipartite

end Erdos556External.TeamC16Bipartite


/-! Private Erdős #556 collaboration under Christian Hissibini.
Reuse both HFS predecessor constructions and the dense bipartite
closure. Only the odd Hamiltonian boundary at order 17 is assumed. -/
namespace Erdos556External.TeamC16Hamiltonian

open RamseyC12 C12RostaFrame C12ShortCircumference
set_option autoImplicit false

macro "brandtDescentFactSmall16%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BrandtDescent name.getId))
macro "teamBipartiteFactSmall16%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `TeamSmallEvenSeeds name.getId))

def Base17 : Prop :=
  ∀ G : Graph 17, ¬ (relation G).Bipartite →
    16*16+4 < 4*G.edgeCount → G.ContainsCycle 17 → G.ContainsCycle 16

private theorem identity_rim {n m : Nat} (G : Graph n) (R : Rim G m) :
    (G.induced R.vertices R.vertices.injective).ContainsCycle m :=
  ⟨id,Function.injective_id,fun i j next=>R.follows i j next⟩

private theorem transport {n m : Nat} (G : Graph n) (E : Fin m↪Fin n)
    (cycle : (G.induced E E.injective).ContainsCycle 16) : G.ContainsCycle 16 := by
  obtain ⟨f,once,links⟩ := cycle
  exact ⟨E∘f,E.injective.comp once,links⟩

private theorem dense_spanning_bipartite {n : Nat} (G : Graph n)
    (large : 17≤n) (_limit : n≤31) (bip : (relation G).Bipartite)
    (dense : (n-1)*(n-1)+4<4*G.edgeCount) (full : G.ContainsCycle n) :
    G.ContainsCycle 16 := by
  have density : TeamC16SeedPrelude.NearQuarter 0 (relation G) := by
    unfold TeamC16SeedPrelude.NearQuarter
    simpa [edge_count G] using dense
  obtain ⟨cycle,distinct,rim⟩ := (C12RimSplice.exact_iff G).mpr full
  have internal : (relation G).HasCycleAtLeast 17 := ⟨n,large,cycle,distinct,rim⟩
  exact (C12RimSplice.exact_iff G).mp
    (TeamC16Bipartite.bipartite (relation G) large density bip internal)

theorem on_boolean (base : Base17) :
    ∀ {n : Nat} (G : Graph n), 17≤n → n≤31 →
    ¬ (relation G).Bipartite → (n-1)*(n-1)+4<4*G.edgeCount →
    G.ContainsCycle n → G.ContainsCycle 16 := by
  classical
  intro n G large limit odd dense hamiltonian
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n=17
    · subst n
      exact base G odd dense hamiltonian
    by_contra avoid
    by_cases found : G.ContainsCycle (n-1)
    · obtain ⟨f,once,links⟩ := found
      let R : Rim G (n-1) := ⟨⟨f,once⟩,links⟩
      let J := G.induced R.vertices R.vertices.injective
      obtain ⟨a,range⟩ := C13HamiltonianPredecessors.one G (by omega) R
      have outside : a∉Set.range R.vertices := fun h=>(range a).mp h rfl
      have degree := SmallEvenOneOutside.cap 14 G R (by omega : n=(n-1)+1)
        (by omega) a outside avoid
      have payment := (brandtDescentFactSmall16% Erdos556External.C13BrandtDescent.remove_edge_count)
        G a R.vertices range
      have remDense : (n-1-1)*(n-1-1)+4<4*J.edgeCount :=
        Order144Arithmetic.preserve_after_low_degree_deletion
          (n:=n-1) (by omega) dense degree payment
      have hJ := identity_rim G R
      by_cases bip : (relation J).Bipartite
      · exact avoid (transport G R.vertices
          (dense_spanning_bipartite J (by omega) (by omega) bip remDense hJ))
      exact avoid (transport G R.vertices
        (ih (n-1) (by omega) J (by omega) (by omega) bip remDense hJ))
    obtain ⟨P⟩ := C13HamiltonianPredecessors.two G (by omega) hamiltonian found dense
    by_cases n74 : n=18
    · have cycle := C12RimSplice.exactRim G P.retained
      exact avoid (show G.ContainsCycle 16 from (show n-2=16 by omega) ▸ cycle)
    let J := G.induced P.retained.vertices P.retained.vertices.injective
    have remDense := C13HamiltonianPairRemainder.density G (by omega) P found odd dense
    have hJ := identity_rim G P.retained
    by_cases bip : (relation J).Bipartite
    · exact avoid (transport G P.retained.vertices
        (dense_spanning_bipartite J (by omega) (by omega) bip remDense hJ))
    exact avoid (transport G P.retained.vertices
      (ih (n-2) (by omega) J (by omega) (by omega) bip remDense hJ))

theorem hamiltonian (base : Base17) {n : Nat} (G : RamseyC9.Graph n)
    (large : 17≤n) (limit : n≤31) (density : TeamC16SeedPrelude.NearQuarter 0 G)
    (nonbip : ¬TeamC16SeedPrelude.BoolBipartite G) (full : ExteriorBlockReduction.ContainsExact G n) :
    ExteriorBlockReduction.ContainsExact G 16 := by
  classical
  let H := (teamBipartiteFactSmall16% Erdos556External.TeamC16Bipartite.boolean) G
  have same : relation H=G := by
    dsimp only [H,C12ShortCircumference.relation]
    cases G
    congr 1
    funext x y
    apply propext
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  have fullH : H.ContainsCycle n := (C12RimSplice.exact_iff H).mp (same.symm ▸ full)
  have odd : ¬(relation H).Bipartite := by
    rw [same]
    exact nonbip
  have denseH : (n-1)*(n-1)+4<4*H.edgeCount := by
    rw [←edge_count H,same]
    simpa [TeamC16SeedPrelude.NearQuarter] using density
  exact same ▸ (C12RimSplice.exact_iff H).mpr
    (on_boolean base H large limit odd denseH fullH)

#print axioms on_boolean
#print axioms hamiltonian
end Erdos556External.TeamC16Hamiltonian


/-! Private Erdős #556 collaboration under Christian Hissibini.
The two exterior vertices replace two actual consecutive rim vertices. -/
namespace Erdos556External.TeamC16Swap

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add)
set_option autoImplicit false

theorem replace (G : Graph 17) (R : Rim G 15) (a b : Fin 17)
    (different : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) (i : Fin 15)
    (left : (relation G).Adj (R.vertices i) a)
    (right : (relation G).Adj b (R.vertices (cycleStep i 3))) :
    ∃ T : Rim G 15, (R.vertices (cycleStep i 1))∉Set.range T.vertices ∧
      (R.vertices (cycleStep i 2))∉Set.range T.vertices := by
  let j₁ := cycleStep i 1
  let j₂ := cycleStep i 2
  let j₃ := cycleStep i 3
  have ij₁ : i≠j₁ := by
    intro e
    have h := congrArg Fin.val e
    change i.val=(i.val+1)%15 at h
    have := i.isLt
    omega
  have ij₂ : i≠j₂ := by
    intro e
    have h := congrArg Fin.val e
    change i.val=(i.val+2)%15 at h
    have := i.isLt
    omega
  have j₁j₂ : j₁≠j₂ := by
    intro e
    have h := congrArg Fin.val e
    change (i.val+1)%15=(i.val+2)%15 at h
    have := i.isLt
    omega
  have j₃j₁ : j₃≠j₁ := by
    intro e
    have h := congrArg Fin.val e
    change (i.val+3)%15=(i.val+1)%15 at h
    have := i.isLt
    omega
  have j₃j₂ : j₃≠j₂ := by
    intro e
    have h := congrArg Fin.val e
    change (i.val+3)%15=(i.val+2)%15 at h
    have := i.isLt
    omega
  have s₁ : cycleStep j₁ 1=j₂ := cycleStep_add i 1 1
  have s₂ : cycleStep j₂ 1=j₃ := cycleStep_add i 2 1
  have step_inj (x y : Fin 15) (h : cycleStep x 1=cycleStep y 1) : x=y := by
    apply Fin.ext
    have eq := congrArg Fin.val h
    change (x.val+1)%15=(y.val+1)%15 at eq
    have := x.isLt
    have := y.isLt
    omega
  let f (j : Fin 15) := if j=j₁ then a else if j=j₂ then b else R.vertices j
  have old_ne_a (j : Fin 15) : R.vertices j≠a := fun e=>ao ⟨j,e⟩
  have old_ne_b (j : Fin 15) : R.vertices j≠b := fun e=>bo ⟨j,e⟩
  have inj : Function.Injective f := by
    intro x y same
    by_cases x1 : x=j₁ <;> by_cases x2 : x=j₂ <;>
      by_cases y1 : y=j₁ <;> by_cases y2 : y=j₂
    all_goals
      simp only [f,j₁j₂.symm,x1,x2,y1,y2,ite_true,ite_false] at same
      first
      | exact (j₁j₂ (x1.symm.trans x2)).elim
      | exact (j₁j₂ (y1.symm.trans y2)).elim
      | exact x1.trans y1.symm
      | exact x2.trans y2.symm
      | exact (different same).elim
      | exact (different same.symm).elim
      | exact (old_ne_a _ same).elim
      | exact (old_ne_a _ same.symm).elim
      | exact (old_ne_b _ same).elim
      | exact (old_ne_b _ same.symm).elim
      | exact R.vertices.injective same
  have next (j : Fin 15) : (relation G).Adj (f j) (f (cycleStep j 1)) := by
    by_cases ji : j=i
    · subst j
      simpa only [f,ij₁,ij₂,ite_false,show cycleStep i 1=j₁ from rfl,ite_true] using left
    by_cases j1 : j=j₁
    · subst j
      simpa only [f,s₁,j₁j₂.symm,ite_true,ite_false] using ab
    by_cases j2 : j=j₂
    · subst j
      simpa only [f,s₂,j₁j₂.symm,j₃j₁,j₃j₂,ite_true,ite_false] using right
    have n1 : cycleStep j 1≠j₁ := fun e=>ji (step_inj j i e)
    have n2 : cycleStep j 1≠j₂ := fun e=>j1 (step_inj j j₁ (e.trans s₁.symm))
    have adj : (relation G).Adj (R.vertices j) (R.vertices (cycleStep j 1)) :=
      R.follows j _ rfl
    simpa only [f,j1,j2,n1,n2,ite_false] using adj
  let T : Rim G 15 := ⟨⟨f,inj⟩,fun x y hy=>by
    have eq : y=cycleStep x 1 := Fin.ext hy
    subst y
    exact next x⟩
  refine ⟨T,?_,?_⟩
  · rintro ⟨j,h⟩
    change f j=R.vertices j₁ at h
    by_cases j1 : j=j₁ <;> by_cases j2 : j=j₂
    all_goals
      simp only [f,j₁j₂.symm,j1,j2,ite_true,ite_false] at h
      first
      | exact old_ne_a _ h.symm
      | exact old_ne_b _ h.symm
      | exact j1 (R.vertices.injective h)
  · rintro ⟨j,h⟩
    change f j=R.vertices j₂ at h
    by_cases j1 : j=j₁ <;> by_cases j2 : j=j₂
    all_goals
      simp only [f,j₁j₂.symm,j1,j2,ite_true,ite_false] at h
      first
      | exact old_ne_a _ h.symm
      | exact old_ne_b _ h.symm
      | exact j2 (R.vertices.injective h)

#print axioms replace

/-- Total degree of the two physical omissions of a 15-cycle. -/
noncomputable def pairWeight (G : Graph 17) (a b : Fin 17) : Nat :=
  (relation G).degreeIn (List.finRange 17) a + (relation G).degreeIn (List.finRange 17) b

def Maximal (G : Graph 17) (P : C13HamiltonianPredecessors.Two G) : Prop :=
  ∀ Q : C13HamiltonianPredecessors.Two G, pairWeight G Q.first Q.second ≤
    pairWeight G P.first P.second

theorem recruit_maximal (G : Graph 17) (hamiltonian : G.ContainsCycle 17)
    (absent : ¬G.ContainsCycle 16) (dense : 16*16+4<4*G.edgeCount) :
    ∃ P : C13HamiltonianPredecessors.Two G, Maximal G P := by
  classical
  obtain ⟨P⟩ := C13HamiltonianPredecessors.two G (by omega) hamiltonian absent dense
  let admissible (w : Nat) := ∃ P : C13HamiltonianPredecessors.Two G,
    pairWeight G P.first P.second=w
  have witness : admissible (pairWeight G P.first P.second) := ⟨P,rfl⟩
  have bound (a b : Fin 17) : pairWeight G a b≤34 := by
    have ca := List.countP_le_length (p:=fun v=>decide ((relation G).Adj a v))
      (l:=List.finRange 17)
    have cb := List.countP_le_length (p:=fun v=>decide ((relation G).Adj b v))
      (l:=List.finRange 17)
    rw [List.length_finRange] at ca cb
    change (relation G).degreeIn (List.finRange 17) a≤17 at ca
    change (relation G).degreeIn (List.finRange 17) b≤17 at cb
    unfold pairWeight
    omega
  obtain ⟨M,top⟩ := Nat.findGreatest_spec (P:=admissible) (bound P.first P.second) witness
  refine ⟨M,fun Q=>?_⟩
  rw [top]
  exact Nat.le_findGreatest (P:=admissible) (bound Q.first Q.second) ⟨Q,rfl⟩

theorem maximal_swap (G : Graph 17) (P : C13HamiltonianPredecessors.Two G)
    (maximal : Maximal G P) (i : Fin 15)
    (x y : Fin 17) (different : x≠y)
    (xOff : x∉Set.range P.retained.vertices) (yOff : y∉Set.range P.retained.vertices)
    (xy : (relation G).Adj x y)
    (left : (relation G).Adj (P.retained.vertices i) x)
    (right : (relation G).Adj y (P.retained.vertices (cycleStep i 3))) :
    pairWeight G (P.retained.vertices (cycleStep i 1)) (P.retained.vertices (cycleStep i 2))
      ≤ pairWeight G P.first P.second := by
  set u := P.retained.vertices (cycleStep i 1)
  set v := P.retained.vertices (cycleStep i 2)
  by_contra! h
  obtain ⟨T,uOff,vOff⟩ := replace G P.retained x y different xOff yOff xy i left right
  have uv : (relation G).Adj u v := P.retained.follows _ _ (congrArg Fin.val (cycleStep_add i 1 1).symm)
  have lower : 17-3 ≤ pairWeight G u v := by
    have p := P.lower
    change 17-3 ≤ pairWeight G P.first P.second at p
    omega
  exact (Nat.not_le_of_lt h) (maximal
    ⟨T,u,v,fun e=>(relation G).loopless u (e.symm ▸ uv),uv,uOff,vOff,lower⟩)

#print axioms recruit_maximal
#print axioms maximal_swap


end Erdos556External.TeamC16Swap


/-! Private Erdős #556 collaboration under Christian Hissibini.
Degree count on the retained (cyclic) 15 vertices of a predecessor pair. -/
namespace Erdos556External.TeamC16PairCount

open Finset
open scoped BigOperators

abbrev I := ZMod 15

def shift (S : Finset I) (k : I) : Finset I :=
  S.map (Equiv.addRight k).toEmbedding

theorem shifted {S : Finset I} {k x : I} : x ∈ shift S k ↔ x-k ∈ S := by
  simp only [shift,mem_map,Equiv.toEmbedding_apply]
  change (∃ y∈S, y+k=x) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨x-k, hx, sub_add_cancel _ _⟩

@[simp] theorem shift_card (S : Finset I) (k : I) : (shift S k).card = S.card :=
  card_map _

@[simp] theorem shift_zero (S : Finset I) : shift S 0 = S := by
  ext x
  simp [shifted]

theorem shift_add (S : Finset I) (j k : I) : shift (shift S j) k = shift S (j+k) := by
  ext x
  simp [shifted, sub_sub, add_comm]

theorem disjoint_shift {S T : Finset I} (h : Disjoint S T) (k : I) :
    Disjoint (shift S k) (shift T k) := by
  rw [disjoint_left] at ⊢ h
  exact fun _ x y => h (shifted.mp x) (shifted.mp y)

theorem card_bound (S : Finset I) : S.card ≤ 15 := by
  simpa [ZMod.card] using card_le_univ S

theorem card_independent {S : Finset I} (h : Disjoint S (shift S 1)) :
    S.card≤7 := by
  have b := card_bound (S ∪ shift S 1)
  rw [card_union_of_disjoint h, shift_card] at b
  omega

def exchangeable (A B : Finset I) : Finset I :=
  (A ∩ shift B (-3)) ∪ (B ∩ shift A (-3))

theorem exchange_bound {A B : Finset I}
    (ha : Disjoint A (shift A 1)) (hb : Disjoint B (shift B 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A) :
    5*(A.card+B.card) ≤ 45+2*(exchangeable A B).card := by
  apply CyclicExchange.exchange_bound
  · exact fun i hi hj=>disjoint_left.mp ha hj (shifted.mpr (by simpa using hi))
  · exact fun i hi hj=>disjoint_left.mp hb hj (shifted.mpr (by simpa using hi))
  · exact fun i hi hj=>disjoint_left.mp ab (shifted.mpr (by simpa using hi)) hj
  · exact fun i hi hj=>disjoint_left.mp ba (shifted.mpr (by simpa using hi)) hj
  · intro i
    simp only [exchangeable,mem_union,mem_inter,shifted,sub_neg_eq_add]

#print axioms exchange_bound

theorem low_sum_cap {A B : Finset I} {deg : I→Nat}
    (ha : Disjoint A (shift A 1)) (hb : Disjoint B (shift B 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A)
    (mass : A.card+B.card=12)
    (general : ∀ i, deg (i+1)+deg (i+2)≤17)
    (cheap : ∀ i ∈ exchangeable A B, deg (i+1)+deg (i+2)≤14) :
    2*((∑ i, deg i)+14)≤262 := by
  classical
  let S := exchangeable A B
  have c : 8≤S.card := by
    have key := exchange_bound ha hb ab ba
    change 5*(A.card+B.card)≤45+2*S.card at key
    omega
  let f : I→Nat := fun i=>deg (i+1)+deg (i+2)
  have low : ∑ i ∈ S, f i ≤ S.card * 14 := by
    calc
      ∑ i ∈ S, f i ≤ ∑ _ ∈ S, 14 := sum_le_sum cheap
      _ = _ := sum_const_nat (fun _ _=>rfl)
  have high : ∑ i ∈ Sᶜ, f i ≤ (15-S.card)*17 := by
    calc
      ∑ i ∈ Sᶜ, f i ≤ ∑ _ ∈ Sᶜ, 17 := sum_le_sum (fun i _=>general i)
      _ = _ := by rw [sum_const_nat (fun _ _=>rfl),card_compl,ZMod.card]
  have part := sum_sdiff (f:=f) (subset_univ S)
  rw [show (Finset.univ \ S) = Sᶜ from rfl] at part
  have shift1 := Equiv.sum_comp (Equiv.addRight (1:I)) deg
  have shift2 := Equiv.sum_comp (Equiv.addRight (2:I)) deg
  have total : ∑ i, f i = 2*∑ i, deg i := by
    dsimp only [f]
    rw [sum_add_distrib]
    change (∑ i, deg (i+1)) + (∑ i, deg (i+2)) = _
    change (∑ i, deg (i+1)) = _ at shift1
    change (∑ i, deg (i+2)) = _ at shift2
    rw [shift1,shift2]
    omega
  rw [total] at part
  have := card_bound S
  omega

#print axioms low_sum_cap

end Erdos556External.TeamC16PairCount


/-! Private Erdős #556 collaboration under Christian Hissibini.
The extremal contact pattern on 15 vertices and its exact finite sums. -/
namespace Erdos556External.TeamC16PairCount

open Finset
open scoped BigOperators

def maximumIndependent : Finset I :=
  univ.filter fun i=>i.val<14 ∧ i.val%2=0

def oppositeMax : Finset I :=
  (shift maximumIndependent 2 ∪ shift maximumIndependent (-2))ᶜ

theorem cardinalities :
    maximumIndependent.card=7 ∧ oppositeMax.card=6 ∧
    (exchangeable maximumIndependent oppositeMax).card=10 := by
  decide

theorem classify (A : Finset I) (ha : Disjoint A (shift A 1)) (max : A.card=7) :
    ∃ d : I, shift A d = maximumIndependent := by
  have na : (A ∪ shift A 1)ᶜ.card = 1 := by
    rw [card_compl,ZMod.card,card_union_of_disjoint ha,shift_card,max]
  obtain ⟨p,hp⟩ := card_eq_one.mp na
  let d : I := 14-p
  let T := shift A d
  have ht : Disjoint T (shift T 1) := by
    dsimp only [T]
    rw [shift_add, add_comm d 1, ←shift_add]
    exact disjoint_shift ha d
  have hgap (x : I) : (x∉T ∧ x∉shift T 1) ↔ x=14 := by
    have h : x-d ∈ (A ∪ shift A 1)ᶜ ↔ x-d=p := by rw [hp,mem_singleton]
    rw [mem_compl,mem_union,not_or,shifted] at h
    rw [show x-d-1=x-1-d by rw [sub_sub,sub_sub,add_comm d 1]] at h
    change (x∉shift A d ∧ x∉shift (shift A d) 1) ↔ _
    rw [shifted,shifted,shifted,h]
    dsimp only [d]
    rw [sub_eq_iff_eq_add,add_sub_cancel]
  have band : ∀ (k : Nat), k<14 → ((k:I) ∈ T ↔ k%2=0) := by
    intro k
    induction k with
    | zero =>
      intro _
      have absent := ((hgap 14).mpr rfl).1
      have s0 : (0:I)∉shift T 1 := by
        rw [shifted,show (0:I)-1=14 by decide]
        exact absent
      have t0 : (0:I)∈T := by
        by_contra h
        have contra := (hgap 0).mp ⟨h,s0⟩
        exact (by decide : (0:I)≠14) contra
      simp [t0]
    | succ k ih =>
      intro hk
      have prev := ih (by omega)
      have noGap : (↑(k+1):I) ≠ 14 := by
        intro contra
        have val := congrArg ZMod.val contra
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k+1<15)] at val
        change k+1=14 at val
        omega
      have s : (↑(k+1):I) ∈ shift T 1 ↔ (k:I)∈T := by
        rw [shifted,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      have flip : (↑(k+1):I) ∈ T ↔ (k:I)∉T := by
        refine ⟨fun y x=>(disjoint_left.mp ht y) (s.mpr x),fun x=>?_⟩
        by_contra y
        exact noGap ((hgap _).mp ⟨y,fun w=>x (s.mp w)⟩)
      have parity : ¬ k%2=0 ↔ (k+1)%2=0 := by omega
      exact flip.trans ((not_congr prev).trans parity)
  refine ⟨d,?_⟩
  change T = _
  ext x
  simp only [maximumIndependent,mem_filter,mem_univ,true_and]
  have z := ZMod.val_lt x
  by_cases small : x.val<14
  · have out := band x.val small
    rw [ZMod.natCast_zmod_val] at out
    exact out.trans (and_iff_right small).symm
  have edge : x = 14 := by
    rw [←ZMod.natCast_zmod_val x]
    exact congrArg (fun k : Nat=>(k:I)) (by omega : x.val=14)
  simp [edge,((hgap 14).mpr rfl).1]
  decide

theorem translate_disjoint {A B : Finset I} {s d : I}
    (h : Disjoint (shift A s) B) : Disjoint (shift (shift A d) s) (shift B d) := by
  rw [shift_add, add_comm d s, ←shift_add]
  exact disjoint_shift h d

theorem upper_pair {A B : Finset I} (ha : Disjoint A (shift A 1))
    (hb : Disjoint B (shift B 1))
    (plus : Disjoint (shift A 2) B) (minus : Disjoint (shift A (-2)) B) :
    A.card+B.card≤13 := by
  by_contra h
  have a := card_independent ha
  have b := card_independent hb
  obtain ⟨d,hd⟩ := classify A ha (by omega)
  have p := translate_disjoint (d:=d) plus
  have q := translate_disjoint (d:=d) minus
  rw [hd] at p q
  have le : shift B d ⊆ oppositeMax := by
    intro x hx
    rw [oppositeMax,mem_compl,mem_union]
    exact fun y=>y.elim (fun h=>(disjoint_left.mp p h) hx)
      (fun h=>(disjoint_left.mp q h) hx)
  have cap := card_le_card le
  rw [shift_card,cardinalities.2.1] at cap
  omega

theorem normalize_high {A B : Finset I} (ha : Disjoint A (shift A 1))
    (hb : Disjoint B (shift B 1))
    (plus : Disjoint (shift A 2) B) (minus : Disjoint (shift A (-2)) B)
    (mass : A.card+B.card=13) :
    (∃ d : I, shift A d = maximumIndependent ∧ shift B d = oppositeMax) ∨
    (∃ d : I, shift B d = maximumIndependent ∧ shift A d = oppositeMax) := by
  have normalize : ∀ P Q : Finset I,
      Disjoint P (shift P 1) → P.card=7 → Q.card=6 →
      Disjoint (shift P 2) Q → Disjoint (shift P (-2)) Q →
      ∃ d : I, shift P d = maximumIndependent ∧ shift Q d = oppositeMax := by
    intro P Q hi cp cq plus minus
    obtain ⟨d,hd⟩ := classify P hi cp
    have p := translate_disjoint (d:=d) plus
    have q := translate_disjoint (d:=d) minus
    rw [hd] at p q
    have le : shift Q d ⊆ oppositeMax := by
      intro x hx
      rw [oppositeMax,mem_compl,mem_union]
      exact fun y=>y.elim (fun h=>(disjoint_left.mp p h) hx)
        (fun h=>(disjoint_left.mp q h) hx)
    refine ⟨d,hd,eq_of_subset_of_card_le le ?_⟩
    rw [shift_card,cardinalities.2.1,cq]
  have a := card_independent ha
  have b := card_independent hb
  by_cases a30 : A.card=7
  · exact Or.inl (normalize A B ha a30 (by omega) plus minus)
  right
  have p := (translate_disjoint (d:=(2:I)) minus).symm
  have q := (translate_disjoint (d:=(-2:I)) plus).symm
  rw [shift_add,show (2:I)+(-2)=0 by decide,shift_zero] at p
  rw [shift_add,show (-2:I)+2=0 by decide,shift_zero] at q
  exact normalize B A hb (by omega) (by omega) p q

def nearGap : Finset I := {11,12,13}

set_option maxRecDepth 2048 in
theorem computed_partition :
    Disjoint nearGap (exchangeable maximumIndependent oppositeMax) ∧ nearGap.card=3 := by
  decide

theorem high_sum_cap {deg : I→Nat}
    (general : ∀ i, deg (i+1)+deg (i+2)≤17)
    (cheap : ∀ i ∈ exchangeable maximumIndependent oppositeMax, deg (i+1)+deg (i+2)≤15)
    (improved : ∀ i ∈ nearGap, deg (i+1)+deg (i+2)≤16) :
    2*((∑ i, deg i)+15)≤262 := by
  classical
  let S := exchangeable maximumIndependent oppositeMax
  let T := nearGap
  let f : I→Nat := fun i=>deg (i+1)+deg (i+2)
  have low : ∑ i ∈ S, f i ≤ S.card * 15 := by
    calc
      ∑ i ∈ S, f i ≤ ∑ _ ∈ S, 15 := sum_le_sum cheap
      _ = _ := sum_const_nat (fun _ _=>rfl)
  have med : ∑ i ∈ T, f i ≤ T.card * 16 := by
    calc
      ∑ i ∈ T, f i ≤ ∑ _ ∈ T, 16 := sum_le_sum improved
      _ = _ := sum_const_nat (fun _ _=>rfl)
  have high : ∑ i ∈ (S∪T)ᶜ, f i ≤ (15-(S∪T).card)*17 := by
    calc
      ∑ i ∈ (S∪T)ᶜ, f i ≤ ∑ _ ∈ (S∪T)ᶜ, 17 := sum_le_sum (fun i _=>general i)
      _ = _ := by rw [sum_const_nat (fun _ _=>rfl),card_compl,ZMod.card]
  have disj : Disjoint S T := computed_partition.1.symm
  rw [card_union_of_disjoint disj] at high
  have p := sum_sdiff (f:=f) (subset_univ (S∪T))
  change (∑ i ∈ (S∪T)ᶜ, f i) + (∑ i ∈ S∪T, f i) = _ at p
  rw [sum_union disj] at p
  have shift1 := Equiv.sum_comp (Equiv.addRight (1:I)) deg
  have shift2 := Equiv.sum_comp (Equiv.addRight (2:I)) deg
  have total : ∑ i, f i = 2*∑ i, deg i := by
    dsimp only [f]
    rw [sum_add_distrib]
    change (∑ i, deg (i+1)) + (∑ i, deg (i+2)) = _
    change (∑ i, deg (i+1)) = _ at shift1
    change (∑ i, deg (i+2)) = _ at shift2
    rw [shift1,shift2]
    omega
  rw [total] at p
  have cs : S.card=10 := cardinalities.2.2
  have ct : T.card=3 := computed_partition.2
  rw [cs] at low
  rw [ct] at med
  rw [cs,ct] at high
  omega

#print axioms upper_pair
#print axioms normalize_high
#print axioms high_sum_cap

end Erdos556External.TeamC16PairCount


/-! Private Erdős #556 collaboration under Christian Hissibini.
A physical Hamiltonian rim by inserting the adjacent exterior pair. -/
namespace Erdos556External.TeamC16Insert

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add cycleRotation_injective)
open ExteriorBlockReduction (ContainsExact)
set_option autoImplicit false

def labels (G : Graph 17) (R : Rim G 15) (i : Fin 15) (a b : Fin 17)
    (j : Fin 17) : Fin 17 :=
  if j.val<15 then R.vertices (cycleStep (cycleStep i 1) j.val)
  else if j.val=15 then a else b

theorem insert (G : Graph 17) (R : Rim G 15) (i : Fin 15) (a b : Fin 17)
    (different : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b)
    (left : (relation G).Adj (R.vertices i) a)
    (right : (relation G).Adj b (R.vertices (cycleStep i 1))) :
    ∃ W : Rim G 17, ∀ j,W.vertices j=labels G R i a b j := by
  let f := labels G R i a b
  let pivot := cycleStep i 1
  have old_ne_a (j : Fin 15) : R.vertices j≠a := fun e=>ao ⟨j,e⟩
  have old_ne_b (j : Fin 15) : R.vertices j≠b := fun e=>bo ⟨j,e⟩
  have inj : Function.Injective f := by
    intro x y same
    have hx := x.isLt
    have hy := y.isLt
    by_cases x0 : x.val<15 <;> by_cases y0 : y.val<15
    · have eq : R.vertices (cycleStep pivot x.val)=R.vertices (cycleStep pivot y.val) := by
        simpa only [f,labels,x0,y0,ite_true] using same
      have eq' : (⟨x.val,x0⟩ : Fin 15)=⟨y.val,y0⟩ :=
        cycleRotation_injective pivot (R.vertices.injective eq)
      exact Fin.ext (congrArg (fun i : Fin 15=>i.val) eq')
    · by_cases y1 : y.val=15
      · have eq : R.vertices (cycleStep pivot x.val)=a := by
          simpa only [f,labels,x0,y0,y1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_a _ eq).elim
      · have eq : R.vertices (cycleStep pivot x.val)=b := by
          simpa only [f,labels,x0,y0,y1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_b _ eq).elim
    · by_cases x1 : x.val=15
      · have eq : a=R.vertices (cycleStep pivot y.val) := by
          simpa only [f,labels,x0,y0,x1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_a _ eq.symm).elim
      · have eq : b=R.vertices (cycleStep pivot y.val) := by
          simpa only [f,labels,x0,y0,x1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_b _ eq.symm).elim
    by_cases x1 : x.val=15 <;> by_cases y1 : y.val=15
    · exact Fin.ext (by omega)
    · exact (different (by simpa only [f,labels,x0,y0,x1,y1,ite_true,ite_false,Nat.lt_irrefl] using same)).elim
    · exact (different ((by simpa only [f,labels,x0,y0,x1,y1,ite_true,ite_false,Nat.lt_irrefl] using same) :
        b=a).symm).elim
    · exact Fin.ext (by omega)
  have next (j : Fin 17) : (relation G).Adj (f j) (f (cycleStep j 1)) := by
    let k := cycleStep j 1
    have jLt := j.isLt
    have kval : k.val=(j.val+1)%17 := rfl
    by_cases interior : j.val<14
    · have ks : k.val=j.val+1 := by rw [kval,Nat.mod_eq_of_lt (by omega)]
      have kl : k.val<15 := by omega
      have jl : j.val<15 := by omega
      have adj : (relation G).Adj (R.vertices (cycleStep pivot j.val))
          (R.vertices (cycleStep pivot (j.val+1))) := by
        rw [←cycleStep_add]
        exact R.follows _ _ rfl
      change (relation G).Adj (f j) (f k)
      have bound : j.val+1<15 := by omega
      simpa only [f,labels,jl,kl,ite_true,ks,bound] using adj
    by_cases at70 : j.val=14
    · have kl : k.val=15 := by rw [kval,at70]
      have fj : f j=R.vertices i := by
        have jl : j.val<15 := by omega
        dsimp only [f,labels]
        rw [ite_eq_left jl,at70,show cycleStep (cycleStep i 1) 14=cycleStep i 15 from cycleStep_add i 1 14]
        congr 1
        apply Fin.ext
        change (i.val+15)%15=i.val
        rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
      have fk : f k=a := by simp [f,labels,kl]
      change (relation G).Adj (f j) (f k)
      rwa [fj,fk]
    by_cases at71 : j.val=15
    · have kl : k.val=16 := by rw [kval,at71]
      change (relation G).Adj (f j) (f k)
      simpa [f,labels,at71,kl] using ab
    have at72 : j.val=16 := by omega
    have kl : k.val=0 := by rw [kval,at72]
    have zero : cycleStep (cycleStep i 1) 0=cycleStep i 1 := Fin.ext (by
      change (pivot.val+0)%15=pivot.val
      rw [Nat.add_zero,Nat.mod_eq_of_lt pivot.isLt])
    change (relation G).Adj (f j) (f k)
    simpa [f,labels,at72,kl,zero] using right
  exact ⟨⟨⟨f,inj⟩,fun j k step=>by
    have eq : k=cycleStep j 1 := Fin.ext step
    subst k
    exact next j⟩,fun _=>rfl⟩

macro "teamC64DegreeFactSmall16%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BrandtNine name.getId))

theorem rim_degree (G : Graph 17) (W : Rim G 17) (avoid : ¬G.ContainsCycle 16)
    (s : Fin 17) :
    let u := W.vertices (cycleStep s 16)
    let v := W.vertices s
    let weight := (relation G).degreeIn (List.finRange 17) u +
      (relation G).degreeIn (List.finRange 17) v
    weight≤17 ∧
      (17≤weight → (relation G).Adj u (W.vertices (cycleStep s 13)) ∧
        (relation G).Adj v (W.vertices (cycleStep s 3))) := by
  dsimp only
  let K := (relation G).induced W.vertices
  have rim (i : Fin 17) : K.Adj i (cycleStep i 1) := W.follows _ _ rfl
  have no : ¬ContainsExact K 16 := by
    rintro ⟨f,inj,path⟩
    exact avoid ((C12RimSplice.exact_iff G).mp ⟨W.vertices∘f,W.vertices.injective.comp inj,path⟩)
  have weight (i : Fin 17) : K.degreeIn (List.finRange 17) i=
      (relation G).degreeIn (List.finRange 17) (W.vertices i) :=
    (teamC64DegreeFactSmall16% RamseyC9.Graph.degreeIn_spanning_labels) (relation G)
      W.vertices W.vertices.injective i
  have result := (HFSAdjacentChords.adjacent_chords K (by omega) rim no s)
  dsimp only at result
  have zero : cycleStep s 0=s := Fin.ext (by
    change (s.val+0)%17=s.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt s.isLt])
  rw [zero,weight,weight] at result
  exact ⟨result.1,result.2.1⟩

#print axioms insert
#print axioms rim_degree

end Erdos556External.TeamC16Insert



/-! Private Erdős #556 collaboration under Christian Hissibini.
Transport the physical 15-rim and its degrees to the cyclic contact-count module. -/
namespace Erdos556External.TeamC16Contacts

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add)
open TeamC16PairCount
open Finset
open scoped BigOperators
set_option autoImplicit false

def index (j : I) : Fin 15 := ⟨j.val,ZMod.val_lt j⟩

def label (j : Fin 15) : I := (j.val:I)

theorem index_label (j : Fin 15) : index (label j)=j := by
  apply Fin.ext
  change (↑j.val:I).val=j.val
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt]

theorem label_index (j : I) : label (index j)=j := ZMod.natCast_zmod_val j

def coords : I ≃ Fin 15 := ⟨index,label,label_index,index_label⟩

theorem index_step (j : I) (k : Nat) : cycleStep (index j) k=index (j+k) := by
  apply Fin.ext
  change (j.val+k)%15=(j+(k:I)).val
  rw [ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]

noncomputable def contacts (G : Graph 17) (R : Rim G 15) (a : Fin 17) : Finset I := by
  classical
  exact univ.filter fun i=>(relation G).Adj a (R.vertices (index i))

theorem touches {G : Graph 17} {R : Rim G 15} {a : Fin 17} {i : I} :
    i ∈ contacts G R a ↔ (relation G).Adj a (R.vertices (index i)) := by
  classical
  simp [contacts]

macro "teamC64OutsideFactSmall16%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13HamiltonianOutsidePair name.getId))

theorem corresponding (G : Graph 17) (R : Rim G 15) (a : Fin 17) :
    contacts G R a =
      ((teamC64OutsideFactSmall16% Erdos556External.C13HamiltonianOutsidePair.touches) G R a).map
        coords.symm.toEmbedding := by
  classical
  ext j
  rw [touches,mem_map]
  constructor
  · intro h
    refine ⟨index j,?_,label_index j⟩
    exact (teamC64OutsideFactSmall16% Erdos556External.C13HamiltonianOutsidePair.contact).mpr h
  rintro ⟨i,h,e⟩
  change label i=j at e
  rw [←e,index_label]
  exact (teamC64OutsideFactSmall16% Erdos556External.C13HamiltonianOutsidePair.contact).mp h

theorem separated (G : Graph 17) (R : Rim G 15) (a : Fin 17)
    (off : a∉Set.range R.vertices) (avoid : ¬G.ContainsCycle 16) :
    Disjoint (contacts G R a) (shift (contacts G R a) 1) := by
  rw [disjoint_left]
  intro i atI prev
  have h := (teamC64OutsideFactSmall16% Erdos556External.C13HamiltonianOutsidePair.noNext)
    G R (by decide) a off avoid
  let j := i-1
  have atJ : j∈contacts G R a := shifted.mp prev
  have p : cycleStep (index j) 1=index i := by
    rw [index_step]
    change index ((i-1)+1)=index i
    rw [sub_add_cancel]
  have jContact := (teamC64OutsideFactSmall16% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp atJ)
  have iContact := (teamC64OutsideFactSmall16% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp atI)
  exact h _ jContact (p.symm ▸ iContact)

theorem cross (G : Graph 17) (R : Rim G 15) (a b : Fin 17)
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) (avoid : ¬G.ContainsCycle 16) :
    Disjoint (shift (contacts G R a) 2) (contacts G R b) := by
  rw [disjoint_left]
  intro i fromA fromB
  have h := (teamC64OutsideFactSmall16% Erdos556External.C13HamiltonianOutsidePair.noTwo)
    G R (by decide) a b diff ao bo ab avoid
  let j := i-2
  have atJ : j∈contacts G R a := shifted.mp fromA
  have p : cycleStep (index j) 2=index i := by
    rw [index_step]
    change index ((i-2)+2)=index i
    rw [sub_add_cancel]
  have jContact := (teamC64OutsideFactSmall16% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp atJ)
  have iContact := (teamC64OutsideFactSmall16% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp fromB)
  exact h _ jContact (p.symm ▸ iContact)

noncomputable def deg (G : Graph 17) (x : Fin 17) : Nat :=
  (relation G).degreeIn (List.finRange 17) x

noncomputable def rimDeg (G : Graph 17) (R : Rim G 15) (i : I) : Nat :=
  deg G (R.vertices (index i))

theorem weight_eq (G : Graph 17) (R : Rim G 15) (a b : Fin 17)
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) :
    TeamC16Swap.pairWeight G a b=(contacts G R a).card+(contacts G R b).card+2 := by
  classical
  let H := relation G
  have all := (teamC64OutsideFactSmall16% Erdos556External.C13HamiltonianOutsidePair.range_plus_two)
    G R (by decide) a b diff ao bo
  have payment (x : Fin 17) (p : H.degreeIn [a,b] x=1) :
    deg G x=(contacts G R x).card+1 := by
    have list := all.countP_eq (fun z=>decide (H.Adj x z))
    change deg G x=H.degreeIn ([a,b]++(List.finRange 15).map R.vertices) x at list
    rw [list,H.degreeIn_append,p]
    change 1+(relation G).degreeIn ((List.finRange 15).map R.vertices) x=_
    rw [(teamC64OutsideFactSmall16% Erdos556External.C13HamiltonianOutsidePair.degree) G R x,
      corresponding,card_map,Nat.add_comm]
  have pa := payment a (by simp [RamseyC9.Graph.degreeIn, H.loopless a, show H.Adj a b from ab])
  have pb := payment b (by simp [RamseyC9.Graph.degreeIn, H.loopless b,
    show H.Adj b a from H.symmetric ab])
  change deg G a+deg G b=_
  omega

theorem edge_sum (G : Graph 17) (R : Rim G 15) (a b : Fin 17)
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices) :
    2*G.edgeCount = (∑ i, rimDeg G R i) + TeamC16Swap.pairWeight G a b := by
  classical
  let H := relation G
  have all := (teamC64OutsideFactSmall16% Erdos556External.C13HamiltonianOutsidePair.range_plus_two)
    G R (by decide) a b diff ao bo
  have sum := (all.map (deg G)).sum_eq
  rw [List.map_append,List.sum_append,List.map_map] at sum
  have handshake := H.degree_sum (List.finRange 17)
  rw [H.edgeCountIn_finRange] at handshake
  change ((List.finRange 17).map (deg G)).sum=2*H.edgeCount at handshake
  rw [show H.edgeCount=G.edgeCount from edge_count G] at handshake
  have fin : ((List.finRange 15).map (deg G ∘ R.vertices)).sum =
      ∑ i : Fin 15, (deg G ∘ R.vertices) i := by
    rw [sum_list_map_count]
    have cover : (List.finRange 15).toFinset=univ := by ext i;simp
    have one (i : Fin 15) : List.count i (List.finRange 15)=1 :=
      List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange _)
    simp [cover,one]
  have zz := coords.sum_comp (deg G ∘ R.vertices)
  change (∑ i, rimDeg G R i)=_ at zz
  rw [handshake,fin,←zz] at sum
  change 2*G.edgeCount=deg G a+deg G b+0+(∑ i, rimDeg G R i) at sum
  change 2*G.edgeCount=(_ : Nat)+ (deg G a+deg G b)
  omega

theorem cheap (G : Graph 17) (P : C13HamiltonianPredecessors.Two G)
    (maximal : TeamC16Swap.Maximal G P) (i : I)
    (exchange : i∈exchangeable (contacts G P.retained P.first) (contacts G P.retained P.second)) :
    rimDeg G P.retained (i+1)+rimDeg G P.retained (i+2)≤
      TeamC16Swap.pairWeight G P.first P.second := by
  have eq1 : cycleStep (index i) 1=index (i+1) := index_step i 1
  have eq2 : cycleStep (index i) 2=index (i+2) := index_step i 2
  have eq3 : cycleStep (index i) 3=index (i+3) := index_step i 3
  have contact3 (x : Fin 17) : i∈shift (contacts G P.retained x) (-3) →
      (relation G).Adj x (P.retained.vertices (cycleStep (index i) 3)) := by
    intro h
    rw [eq3]
    apply touches.mp
    simpa only [sub_neg_eq_add] using shifted.mp h
  have go (x y : Fin 17) (d : x≠y) (xo : x∉Set.range P.retained.vertices)
      (yo : y∉Set.range P.retained.vertices) (xy : (relation G).Adj x y)
      (onx : i∈contacts G P.retained x) (ony : i∈shift (contacts G P.retained y) (-3)) :=
    TeamC16Swap.maximal_swap G P maximal (index i) x y d xo yo xy
      ((relation G).symmetric (touches.mp onx)) (contact3 y ony)
  rw [exchangeable,mem_union,mem_inter,mem_inter] at exchange
  rcases exchange with h|h
  · have o := go P.first P.second P.different P.freshFirst P.freshSecond P.edge h.1 h.2
    rw [eq1,eq2] at o
    exact o
  have o := go P.second P.first P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) h.1 h.2
  rw [eq1,eq2] at o
  exact o

#print axioms edge_sum
#print axioms weight_eq
#print axioms cheap

end Erdos556External.TeamC16Contacts



/-! Private Erdős #556 collaboration under Christian Hissibini.
The actual Hamiltonian insertions in the order-17 boundary argument. -/
namespace Erdos556External.TeamC16InsertBounds

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open TeamC16PairCount TeamC16Contacts TeamC16Insert
open Finset
set_option autoImplicit false

theorem intersection_lower {A B : Finset I}
    (ha : Disjoint A (shift A 1)) (ab : Disjoint (shift A 2) B) :
    2*A.card+B.card≤15+(shift A 1∩B).card := by
  have p := disjoint_shift ha 1
  rw [shift_add,show (1:I)+1=2 by decide] at p
  have cover : shift A 1∪B ⊆ (shift A 2)ᶜ := by
    intro j h
    rw [mem_union] at h
    rw [mem_compl]
    exact fun bad=>h.elim (fun good=>(disjoint_left.mp p good) bad)
      (fun good=>(disjoint_left.mp ab bad) good)
  have lower := card_le_card cover
  have mass := card_union_add_card_inter (shift A 1) B
  rw [card_compl,ZMod.card,shift_card] at lower
  rw [shift_card] at mass
  have := card_independent ha
  omega

theorem with_slot (G : Graph 17) (R : Rim G 15) {a b : Fin 17} {j : I}
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b)
    (starts : j∈contacts G R a) (ends : j+1∈contacts G R b) :
    ∃ W : Rim G 17, ∀ k,W.vertices k=labels G R (index j) a b k := by
  apply insert G R (index j) a b diff ao bo ab
  · exact (relation G).symmetric (touches.mp starts)
  rw [show cycleStep (index j) 1=index (j+1) from index_step j 1]
  exact touches.mp ends

theorem interior_label (G : Graph 17) (R : Rim G 15) (j : I) (a b : Fin 17)
    (k : Fin 17) (h : k.val<15) :
    labels G R (index j) a b k=R.vertices (index (j+1+(k.val:I))) := by
  unfold labels
  rw [ite_eq_left h,show cycleStep (index j) 1=index (j+1) from index_step j 1,
    index_step]

theorem same_edge (G : Graph 17) (R : Rim G 15) (avoid : ¬G.ContainsCycle 16)
    {a b : Fin 17} (W : Rim G 17) (i j : I)
    (hw : ∀ k,W.vertices k=labels G R (index j) a b k) (gap : i+1≠j) :
    rimDeg G R (i+1)+rimDeg G R (i+2)≤17 := by
  let r : I := i+1-(j+1)
  let k : Nat := r.val
  have rk : (k:I)=r := ZMod.natCast_zmod_val r
  have room : k<14 := by
    have l := ZMod.val_lt r
    by_contra! h
    have eq : k=14 := by change k<15 at l;omega
    have h1 : r=-1 := by rw [←rk,eq];decide
    apply gap
    have h2 := (sub_eq_iff_eq_add.mp h1)
    change i+1 = -1+(j+1) at h2
    rwa [add_comm j 1,←add_assoc,neg_add_cancel,zero_add] at h2
  let s : Fin 17 := ⟨k+1,by omega⟩
  let p : Fin 17 := ⟨k,by omega⟩
  have sp : cycleStep s 16=p := by
    apply Fin.ext
    change (k+1+16)%17=k
    omega
  have ar : j+1+(k:I)=i+1 := by
    rw [rk,add_comm,sub_add_cancel]
  have br : j+1+(s.val:I)=i+2 := by
    change j+1+((k+1:Nat):I)=i+2
    rw [Nat.cast_add,Nat.cast_one,←add_assoc,ar,add_assoc,show (1:I)+1=2 by decide]
  have hp : W.vertices p = R.vertices (index (i+1)) := by
    rw [hw,interior_label _ _ _ _ _ _ (by change k<15;omega)]
    change R.vertices (index (j+1+(k:I)))=_
    rw [ar]
  have hs : W.vertices s = R.vertices (index (i+2)) := by
    rw [hw,interior_label _ _ _ _ _ _ (by change k+1<15;omega),br]
  obtain ⟨cap,_⟩ := rim_degree G W avoid s
  rw [sp,hp,hs] at cap
  exact cap

theorem general (G : Graph 17) (P : C13HamiltonianPredecessors.Two G)
    (avoid : ¬G.ContainsCycle 16) (i : I) :
    rimDeg G P.retained (i+1)+rimDeg G P.retained (i+2)≤17 := by
  classical
  let A := contacts G P.retained P.first
  let B := contacts G P.retained P.second
  have ha : Disjoint A (shift A 1) := separated G P.retained P.first P.freshFirst avoid
  have hb : Disjoint B (shift B 1) := separated G P.retained P.second P.freshSecond avoid
  have ab : Disjoint (shift A 2) B :=
    cross G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge avoid
  have n := intersection_lower ha ab
  have wa := (weight_eq G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge)
  change TeamC16Swap.pairWeight G P.first P.second=A.card+B.card+2 at wa
  have p := P.lower
  change 17-3≤TeamC16Swap.pairWeight G P.first P.second at p
  have ca := card_independent ha
  have cb := card_independent hb
  let J := shift A 1∩B
  change 2*A.card+B.card≤15+J.card at n
  have some : ∃ m∈J, m≠i+2 := by
    by_contra! all
    have sub : J⊆{i+2} := fun m hm=>mem_singleton.mpr (all m hm)
    have upper := card_le_card sub
    rw [card_singleton] at upper
    omega
  obtain ⟨m,two,distinct⟩ := some
  have both := mem_inter.mp two
  obtain ⟨W,hw⟩ := with_slot G P.retained P.different P.freshFirst P.freshSecond
    P.edge (shifted.mp both.1) (by simpa using both.2)
  have gap : i+1≠m-1 := by
    intro equ
    have h : m=(i+1)+1 := sub_eq_iff_eq_add.mp equ.symm
    rw [add_assoc,show (1:I)+1=2 by decide] at h
    exact distinct h
  exact same_edge G P.retained avoid W i (m-1) hw gap

#print axioms general

end Erdos556External.TeamC16InsertBounds



/-! Private Erdős #556 collaboration under Christian Hissibini.
Close the odd Hamiltonian boundary from the order-17 contact profiles. -/
namespace Erdos556External.TeamC16Base

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open TeamC16PairCount TeamC16Contacts TeamC16Insert TeamC16InsertBounds
open Finset
open scoped BigOperators
set_option autoImplicit false

private theorem exceptional_slots :
    (0:I)∈maximumIndependent ∧ (1:I)∈oppositeMax ∧
    (11:I)∈oppositeMax ∧ (12:I)∈maximumIndependent ∧
    (13:I)∉maximumIndependent ∧ (14:I)∉maximumIndependent ∧
    (14:I)∉oppositeMax := by decide

private theorem translate_add (i j d : I) : (i-d)+j=(i+j)-d := by
  rw [sub_eq_add_neg,sub_eq_add_neg,add_right_comm]

private theorem placed (G : Graph 17) (R : Rim G 15) (d u : I) (a b : Fin 17)
    {W : Rim G 17} (hw : ∀ k,W.vertices k=labels G R (index (u-d)) a b k)
    (k : Fin 17) (h : k.val<15) :
    W.vertices k=R.vertices (index ((u+1+(k.val:I))-d)) := by
  rw [hw,interior_label G R (u-d) a b k h,translate_add,translate_add]

private theorem gaps (G : Graph 17) (P : C13HamiltonianPredecessors.Two G)
    (avoid : ¬G.ContainsCycle 16) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (i : I) (member : i∈nearGap) :
    rimDeg G P.retained ((i+1)-d)+rimDeg G P.retained ((i+2)-d) ≤16 := by
  let R := P.retained
  let a := P.first
  let b := P.second
  have translateA (x : I) : x∈maximumIndependent ↔ x-d∈contacts G R a := by
    rw [←aShape,shifted]
  have translateB (x : I) : x∈oppositeMax ↔ x-d∈contacts G R b := by
    rw [←bShape,shifted]
  have before : (0:I)-d∈contacts G R a := (translateA _).mp exceptional_slots.1
  have after : ((0:I)-d)+1∈contacts G R b := by
    rw [translate_add,zero_add]
    exact (translateB _).mp exceptional_slots.2.1
  obtain ⟨U,hu⟩ := with_slot G R P.different P.freshFirst P.freshSecond P.edge before after
  have before' : (11:I)-d∈contacts G R b := (translateB _).mp exceptional_slots.2.2.1
  have after' : ((11:I)-d)+1∈contacts G R a := by
    rw [translate_add,show (11:I)+1=12 by decide]
    exact (translateA _).mp exceptional_slots.2.2.2.1
  obtain ⟨V,hv⟩ := with_slot G R P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) before' after'
  have uAt34 := placed G R d 0 a b hu (11:Fin 17) (by decide)
  have uAt35 := placed G R d 0 a b hu (12:Fin 17) (by decide)
  have uAt36 := placed G R d 0 a b hu (13:Fin 17) (by decide)
  have vAt36 := placed G R d 11 b a hv (2:Fin 17) (by decide)
  have vAtZero := placed G R d 11 b a hv (3:Fin 17) (by decide)
  change U.vertices 11=R.vertices (index ((12:I)-d)) at uAt34
  change U.vertices 12=R.vertices (index ((13:I)-d)) at uAt35
  change U.vertices 13=R.vertices (index ((14:I)-d)) at uAt36
  change V.vertices 2=R.vertices (index ((14:I)-d)) at vAt36
  change V.vertices 3=R.vertices (index ((0:I)-d)) at vAtZero
  have uFirst : U.vertices 15=a := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(15:Fin 17).val<15) |>.trans (ite_eq_left rfl)
  have uSecond : U.vertices 16=b := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(16:Fin 17).val<15) |>.trans (ite_eq_right (by decide))
  have vSecond : V.vertices 16=a := by
    rw [hv]
    exact ite_eq_right (by decide : ¬(16:Fin 17).val<15) |>.trans (ite_eq_right (by decide))
  have absentA35 : ¬(relation G).Adj (R.vertices (index ((13:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.1 ((translateA 13).mpr (touches.mpr ((relation G).symmetric e)))
  have absentA36 : ¬(relation G).Adj (R.vertices (index ((14:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.2.1 ((translateA 14).mpr (touches.mpr ((relation G).symmetric e)))
  have absentB36 : ¬(relation G).Adj (R.vertices (index ((14:I)-d))) b :=
    fun e=>exceptional_slots.2.2.2.2.2.2 ((translateB 14).mpr (touches.mpr ((relation G).symmetric e)))
  simp only [nearGap,mem_insert,mem_singleton] at member
  rcases member with rfl|rfl|rfl
  · have p := (rim_degree G U avoid 12).2
    change (17≤deg G (U.vertices 11)+deg G (U.vertices 12) → _ ∧
      (relation G).Adj (U.vertices 12) (U.vertices 15)) at p
    rw [uAt34,uAt35,uFirst] at p
    change deg G (R.vertices (index ((12:I)-d)))+deg G (R.vertices (index ((13:I)-d)))≤16
    by_contra! h
    exact absentA35 (p h).2
  · have p := (rim_degree G U avoid 13).2
    change (17≤deg G (U.vertices 12)+deg G (U.vertices 13) → _ ∧
      (relation G).Adj (U.vertices 13) (U.vertices 16)) at p
    rw [uAt35,uAt36,uSecond] at p
    change deg G (R.vertices (index ((13:I)-d)))+deg G (R.vertices (index ((14:I)-d)))≤16
    by_contra! h
    exact absentB36 (p h).2
  have p := (rim_degree G V avoid 3).2
  change (17≤deg G (V.vertices 2)+deg G (V.vertices 3) →
    (relation G).Adj (V.vertices 2) (V.vertices 16) ∧ _) at p
  rw [vAt36,vAtZero,vSecond] at p
  change deg G (R.vertices (index ((14:I)-d)))+deg G (R.vertices (index ((0:I)-d)))≤16
  by_contra! h
  exact absentA36 (p h).1

private theorem high (G : Graph 17) (P : C13HamiltonianPredecessors.Two G)
    (best : TeamC16Swap.Maximal G P) (avoid : ¬G.ContainsCycle 16) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (weight : TeamC16Swap.pairWeight G P.first P.second=15) :
    4*G.edgeCount≤262 := by
  let R := P.retained
  let A := contacts G R P.first
  let B := contacts G R P.second
  let D (i : I) := rimDeg G R (i-d)
  have cap (i : I) : D (i+1)+D (i+2)≤17 := by
    dsimp only [D]
    rw [←translate_add,←translate_add]
    exact general G P avoid (i-d)
  have pay (i : I) (hi : i∈exchangeable maximumIndependent oppositeMax) :
      D (i+1)+D (i+2)≤15 := by
    have h : i-d∈exchangeable A B := by
      rw [←aShape,←bShape,exchangeable,mem_union,mem_inter,mem_inter,
        shifted,shifted,shifted,shifted] at hi
      simpa only [exchangeable,mem_union,mem_inter,shifted,sub_sub,
        add_comm d (-3)] using hi
    dsimp only [D]
    rw [←translate_add,←translate_add]
    simpa only [weight] using cheap G P best (i-d) h
  have capD := high_sum_cap (deg:=D) cap pay (gaps G P avoid d aShape bShape)
  have trans : (∑ i, D i) = ∑ i, rimDeg G R i := by
    have eq : (∑ i, rimDeg G R (i+(-d))) = ∑ i, rimDeg G R i :=
      Equiv.sum_comp (Equiv.addRight (-d)) (rimDeg G R)
    simpa only [D,sub_eq_add_neg] using eq
  rw [trans] at capD
  have edges := edge_sum G R P.first P.second P.different P.freshFirst P.freshSecond
  rw [weight] at edges
  omega

private def reverse {G : Graph 17} (P : C13HamiltonianPredecessors.Two G) :
    C13HamiltonianPredecessors.Two G :=
  ⟨P.retained,P.second,P.first,P.different.symm,(relation G).symmetric P.edge,
    P.freshSecond,P.freshFirst,by rw [Nat.add_comm];exact P.lower⟩

private theorem reversed_best {G : Graph 17} {P : C13HamiltonianPredecessors.Two G}
    (best : TeamC16Swap.Maximal G P) : TeamC16Swap.Maximal G (reverse P) := by
  intro Q
  have base := best Q
  unfold TeamC16Swap.pairWeight at base ⊢
  dsimp only [reverse]
  rw [Nat.add_comm ((relation G).degreeIn (List.finRange 17) P.second)]
  exact base

theorem base : TeamC16Hamiltonian.Base17 := by
  intro G _ dense hamiltonian
  by_contra avoid
  obtain ⟨P,best⟩ := TeamC16Swap.recruit_maximal G hamiltonian avoid dense
  let A := contacts G P.retained P.first
  let B := contacts G P.retained P.second
  have ha : Disjoint A (shift A 1) := separated G P.retained P.first P.freshFirst avoid
  have hb : Disjoint B (shift B 1) := separated G P.retained P.second P.freshSecond avoid
  have ab : Disjoint (shift A 2) B :=
    cross G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge avoid
  have ba : Disjoint (shift B 2) A :=
    cross G P.retained P.second P.first P.different.symm P.freshSecond P.freshFirst
      ((relation G).symmetric P.edge) avoid
  have abs : Disjoint (shift A (-2)) B := by
    have p := (translate_disjoint (d:=(-2:I)) ba).symm
    rw [shift_add,show (-2:I)+2=0 by decide,shift_zero] at p
    exact p
  have bound := upper_pair ha hb ab abs
  have credit : TeamC16Swap.pairWeight G P.first P.second=A.card+B.card+2 :=
    weight_eq G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge
  have w := P.lower
  change 17-3≤TeamC16Swap.pairWeight G P.first P.second at w
  by_cases small : A.card+B.card=12
  · have weight : TeamC16Swap.pairWeight G P.first P.second=14 := by omega
    have low := low_sum_cap (deg:=rimDeg G P.retained) ha hb ab ba small
      (general G P avoid) (fun i h=>by simpa only [weight] using cheap G P best i h)
    have edges := edge_sum G P.retained P.first P.second P.different P.freshFirst P.freshSecond
    rw [weight] at edges
    omega
  have weight : TeamC16Swap.pairWeight G P.first P.second=15 := by omega
  rcases normalize_high ha hb ab abs (by omega) with ⟨d,pa,pb⟩|⟨d,pb,pa⟩
  · have e := high G P best avoid d pa pb weight
    omega
  have wt : TeamC16Swap.pairWeight G (reverse P).first (reverse P).second=15 := by
    simpa only [TeamC16Swap.pairWeight,reverse,Nat.add_comm] using weight
  have e := high G (reverse P) (reversed_best best) avoid d pb pa wt
  omega

#print axioms base
end Erdos556External.TeamC16Base


/-! Exceptional starting bounds for the C16 exterior-block induction. -/
namespace Erdos556External.TeamC16Seeds

open RamseyC9 ExteriorBlockReduction TeamC16SeedPrelude
set_option autoImplicit false

theorem contains {n : Nat} (G : Graph n) (limit : n≤31)
    (dense : NearQuarter 0 G) (edgeMinimum : 15*(n-1)<2*G.edgeCount) :
    ContainsExact G 16 := by
  by_contra absent
  have long := long_cycle G edgeMinimum
  have over : G.HasCycleAtLeast 17 := by
    obtain ⟨c,bound,cycle,distinct,rim⟩ := long
    by_cases exactLength : c=16
    · subst c
      exact (absent ⟨cycle,distinct,rim⟩).elim
    exact ⟨c,by omega,cycle,distinct,rim⟩
  obtain ⟨s,labels,inj,sizeLow,sizeHigh,remaining,terminal⟩ :=
    exists_terminal_induced G (by decide) dense over
  apply absent
  apply exact_cycle_of_induced G labels inj
  by_cases split : BoolBipartite (G.induced labels)
  · apply TeamC16Bipartite.bipartite (G.induced labels) sizeLow remaining split
    rcases terminal with spanning | ⟨_,cycle⟩
    · obtain ⟨vertices,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,vertices,distinct,rim⟩
    · exact cycle
  · exact TeamC16Hamiltonian.hamiltonian TeamC16Base.base (G.induced labels)
      sizeLow (sizeHigh.trans limit) remaining split
      (terminal.resolve_right (fun alternative => split alternative.1))

theorem order30 (G : Graph 30) (absent : ¬ContainsExact G 16) : G.edgeCount≤217 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

theorem order31 (G : Graph 31) (absent : ¬ContainsExact G 16) : G.edgeCount≤226 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

#check order30
#check order31
#print axioms order30
#print axioms order31

end Erdos556External.TeamC16Seeds


/-! Circumference bound for the two exceptional orders of C14. -/
namespace Erdos556External.TeamC14SeedPrelude

open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

export TeamC36SeedPrelude (NearQuarter BoolBipartite exists_terminal_induced)

private theorem small_block {s : Nat} (B : Graph s) (small : s ≤ 13) :
    2 * B.edgeCount ≤ 13 * (s - 1) := by
  have sum := B.degree_sum (List.finRange s)
  rw [B.edgeCountIn_finRange] at sum
  have sumBound : ∀ names : List (Fin s),
      (names.map (B.degreeIn (List.finRange s))).sum ≤ names.length * (s - 1) := by
    intro names
    induction names with
    | nil => simp
    | cons v tail ih =>
      have member : v ∈ List.finRange s := by simp
      have deg := B.degreeIn_le_pred_length member
      rw [List.length_finRange] at deg
      simpa only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul, Nat.add_comm]
        using Nat.add_le_add ih deg
  have bounded := sumBound (List.finRange s)
  rw [List.length_finRange] at bounded
  exact (show 2 * B.edgeCount ≤ s * (s - 1) by omega).trans
    (Nat.mul_le_mul_right (s - 1) small)

theorem connected_block_bound {s : Nat} (B : Graph s) (connected : B.IsTwoConnected)
    (avoidLong : ¬ B.HasCycleAtLeast 14) : 2 * B.edgeCount ≤ 13 * (s - 1) := by
  by_cases small : s ≤ 13
  · exact small_block B small
  · have large : 14 ≤ s := by omega
    have cap := KopylovEven.kopylov_even (m := 7) B (by decide) large connected avoidLong
    have first : Nat.choose 8 2 = 28 := by decide
    have second : Nat.choose 12 2 = 66 := by decide
    rw [first, second, show s - 7 - 1 = s - 8 by omega,
      show s - 2 * 7 + 2 = s - 12 by omega] at cap
    change B.edgeCount ≤ max (28 + 6 * (s - 8)) (66 + 2 * (s - 12)) at cap
    by_cases ordering : 28 + 6 * (s - 8) ≤ 66 + 2 * (s - 12)
    · rw [max_eq_right ordering] at cap
      omega
    · rw [max_eq_left (by omega)] at cap
      omega

theorem long_cycle {n : Nat} (G : Graph n)
    (dense : 13 * (n - 1) < 2 * G.edgeCount) : G.HasCycleAtLeast 14 := by
  by_contra absent
  exact (Nat.not_lt_of_ge (TeamC36SeedPrelude.circumference_bound G (by decide) absent
    (fun _ B => connected_block_bound B))) dense

#print axioms long_cycle
end Erdos556External.TeamC14SeedPrelude





/-! Private Erdős #556 collaboration under Christian Hissibini. Find an
actual 7×7 cut with at most 5 missing edges and close the path of
length 13 on a retained edge. No approximation to the bipartition or
the induced graph enters the proof. -/
namespace Erdos556External.TeamC14Bipartite

open RamseyC9 ExteriorBlockReduction C13BipartiteDefects
open scoped BigOperators
set_option autoImplicit false

private theorem rooted_subset {n k : Nat} (S : Finset (Fin n)) (x : Fin n) (xIn : x∈S)
    (enough : k+1≤S.card) :
    ∃ A : Fin (k+1) ↪ Fin n,A 0=x ∧ (∀ i,A i∈S) := by
  classical
  have count : (S.erase x).card+1=S.card := Finset.card_erase_add_one xIn
  obtain ⟨tail,sub,size⟩ := Finset.exists_subset_card_eq (s:=S.erase x) (n:=k) (by omega)
  have exactly : Fintype.card (↥(tail : Set (Fin n)))=k := (Fintype.card_coe tail).trans size
  let e : Fin k ≃ ↥(tail : Set (Fin n)) :=
    (finCongr exactly.symm).trans (Fintype.equivFin _).symm
  let label : Fin (k+1)→Fin n := Fin.cases x (fun j=>(e j).val)
  have survive (j : Fin k) : (e j).val∈S.erase x := sub (e j).property
  have inject : Function.Injective label := by
    intro u v eq
    induction u using Fin.cases <;> induction v using Fin.cases
    · rfl
    · rename_i j
      have h : x=(e j).val := eq
      exact ((Finset.mem_erase.mp (survive j)).1 h.symm).elim
    · rename_i j
      have h : (e j).val=x := eq
      exact ((Finset.mem_erase.mp (survive j)).1 h).elim
    rename_i i j
    exact congrArg Fin.succ (e.injective (Subtype.ext eq))
  refine ⟨⟨label,inject⟩,rfl,?_⟩
  intro i
  induction i using Fin.cases with
  | zero => exact xIn
  | succ j => exact Finset.mem_of_mem_erase (survive j)

private theorem side_capacity {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ x y,G.Adj x y → part x≠part y) (c : Bool)
    (long : G.HasCycleAtLeast 15) : 7≤(side part c).card := by
  classical
  obtain ⟨len,lower,cycle,injective,rim⟩ := long
  let e (i : Fin 7) : Fin len := ⟨2*i.val,by have := i.isLt;omega⟩
  let o (i : Fin 7) : Fin len := ⟨2*i.val+1,by have := i.isLt;omega⟩
  have pair (i : Fin 7) : G.Adj (cycle (e i)) (cycle (o i)) := by
    have shift : cycleStep (e i) 1=o i := by
      apply Fin.ext
      change (2*i.val+1)%len=2*i.val+1
      exact Nat.mod_eq_of_lt (by have := i.isLt;omega)
    simpa only [shift] using rim (e i)
  let chosen (i : Fin 7) := if part (cycle (e i))=c then e i else o i
  let pick (i : Fin 7) := cycle (chosen i)
  have place (i : Fin 7) : part (pick i)=c := by
    unfold pick chosen
    split
    · assumption
    · rename_i wrong
      have opposite := proper _ _ (pair i)
      cases atEven : part (cycle (e i)) <;>
        cases atOdd : part (cycle (o i)) <;> cases c <;> simp_all
  have oneToOne : Function.Injective pick := by
    intro i j same
    have hit := congrArg Fin.val (injective same)
    unfold chosen at hit
    split at hit <;> split at hit <;> apply Fin.ext <;>
      dsimp only [e,o] at hit <;> omega
  have subset : (Finset.univ.image pick : Finset (Fin n))⊆side part c := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (member part c _).mpr (place i)
  have count := Finset.card_le_card subset
  rwa [Finset.card_image_of_injective _ oneToOne,Finset.card_univ,Fintype.card_fin] at count

private noncomputable def boolean {n : Nat} (G : Graph n) : RamseyC12.Graph n := by
  classical
  refine ⟨fun x y=>decide (G.Adj x y),?_,?_⟩
  · intro x y
    by_cases edge : G.Adj x y
    · simp [edge,G.symmetric edge]
    · have reverse : ¬ G.Adj y x := fun h=>edge (G.symmetric h)
      simp [edge,reverse]
  · intro x
    simp [G.loopless x]

private theorem cycle_of_rectangle {n : Nat} (G : Graph n) (X Y : Finset (Fin n))
    (xCount : X.card=7) (yCount : Y.card=7) (separate : Disjoint X Y)
    (budget : (TeamC72Trim.missing (boolean G).adj X Y).card+2≤7) :
    ContainsExact G 14 := by
  classical
  let H := boolean G
  change (TeamC72Trim.missing H.adj X Y).card+2≤7 at budget
  have present : ∃ x∈X,∃ y∈Y,G.Adj x y := by
    by_contra! none
    have allMissing : TeamC72Trim.missing H.adj X Y = X ×ˢ Y := by
      ext p
      simp only [TeamC72Trim.missing, Finset.mem_filter]
      constructor
      · exact And.left
      · intro cross
        obtain ⟨left,right⟩ := Finset.mem_product.mp cross
        have absent := none p.1 left p.2 right
        exact ⟨cross,by change decide (G.Adj p.1 p.2)=false; exact decide_eq_false absent⟩
    change (TeamC72Trim.missing H.adj X Y).card+2≤7 at budget
    rw [allMissing,Finset.card_product,xCount,yCount] at budget
    omega
  obtain ⟨x,hx,y,hy,edge⟩ := present
  obtain ⟨A,firstA,inX⟩ :=
    rooted_subset
      (k:=6) X x hx (by omega)
  obtain ⟨B,firstB,inY⟩ :=
    rooted_subset
      (k:=6) Y y hy (by omega)
  have outside : Disjoint (Set.range A) (Set.range B) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨i,rfl⟩ ⟨j,same⟩
    exact Finset.disjoint_left.mp separate (inX i) (same ▸ inY j)
  let relabel : (Fin 7 × Fin 7) ↪ (Fin n × Fin n) :=
    ⟨fun xy=>(A xy.1,B xy.2),by
      intro p q hit
      exact Prod.ext (A.injective (congrArg Prod.fst hit)) (B.injective (congrArg Prod.snd hit))⟩
  have included : (C13BrandtPrescribedBipartite.absent H A B).map relabel ⊆
      TeamC72Trim.missing H.adj X Y := by
    intro p hp
    obtain ⟨⟨i,j⟩,missing,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨inX i,inY j⟩,(Finset.mem_filter.mp missing).2⟩
  have enough := Finset.card_le_card included
  rw [Finset.card_map] at enough
  obtain ⟨Q⟩ := C13BrandtPrescribedBipartite.from_zero H A B outside (by omega)
  have start : Q.vertex 0=x := Q.first.trans firstA
  have finish : Q.vertex (Fin.last 13)=y := Q.last.trans firstB
  let path : G.SimplePath 13 x y :=
    ⟨Q.vertex,Q.injective,start,finish,fun i=>of_decide_eq_true (Q.consecutive i)⟩
  exact ⟨path.vertex,path.injective,G.cycle_embedding_of_closed_path path (G.symmetric edge)⟩

theorem bipartite {n : Nat} (G : Graph n) (lower : 15≤n)
    (dense : TeamC14SeedPrelude.NearQuarter 0 G) (split : TeamC14SeedPrelude.BoolBipartite G)
    (long : G.HasCycleAtLeast 15) : ContainsExact G 14 := by
  classical
  obtain ⟨part,proper⟩ := split
  let A := side part false
  let B := side part true
  let H := boolean G
  have counts : (TeamC72Trim.missing H.adj A B).card =
      ∑ x∈A,(defects G part false x).card := by
    unfold TeamC72Trim.missing
    simp only [Finset.card_eq_sum_ones]
    rw [Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [←Finset.sum_filter]
    have row : B.filter (fun y=>H.adj x y=false) = defects G part false x := by
      ext y
      simp [B,H,boolean,defects_spec]
    rw [row]
  have ledger := oriented G part proper false
  change G.edgeCount+(∑ x∈A,(defects G part false x).card)=A.card*B.card at ledger
  rw [←counts] at ledger
  have size : A.card+B.card=n := size_sum part false
  have deficit := TeamC72Trim.deficit (n:=n) (e:=G.edgeCount)
    (by omega) size (by omega) (by simpa [TeamC14SeedPrelude.NearQuarter] using dense)
  have left : 7≤A.card := side_capacity G part proper false long
  have right : 7≤B.card := side_capacity G part proper true long
  obtain ⟨X,subX,Y,subY,xCount,yCount,window⟩ :=
    TeamC72Trim.trim H.adj A B 7 (by decide) left right (by omega)
  have disjoint : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro v hx hy
    exact Bool.false_ne_true (((member part false _).mp (subX hx)).symm.trans
      ((member part true _).mp (subY hy)))
  exact cycle_of_rectangle G X Y xCount yCount disjoint window

#print axioms bipartite

end Erdos556External.TeamC14Bipartite


/-! Private Erdős #556 collaboration under Christian Hissibini.
Reuse both HFS predecessor constructions and the dense bipartite
closure. Only the odd Hamiltonian boundary at order 15 is assumed. -/
namespace Erdos556External.TeamC14Hamiltonian

open RamseyC12 C12RostaFrame C12ShortCircumference
set_option autoImplicit false

macro "brandtDescentFactSmall14%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BrandtDescent name.getId))
macro "teamBipartiteFactSmall14%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `TeamSmallEvenSeeds name.getId))

def Base15 : Prop :=
  ∀ G : Graph 15, ¬ (relation G).Bipartite →
    14*14+4 < 4*G.edgeCount → G.ContainsCycle 15 → G.ContainsCycle 14

private theorem identity_rim {n m : Nat} (G : Graph n) (R : Rim G m) :
    (G.induced R.vertices R.vertices.injective).ContainsCycle m :=
  ⟨id,Function.injective_id,fun i j next=>R.follows i j next⟩

private theorem transport {n m : Nat} (G : Graph n) (E : Fin m↪Fin n)
    (cycle : (G.induced E E.injective).ContainsCycle 14) : G.ContainsCycle 14 := by
  obtain ⟨f,once,links⟩ := cycle
  exact ⟨E∘f,E.injective.comp once,links⟩

private theorem dense_spanning_bipartite {n : Nat} (G : Graph n)
    (large : 15≤n) (_limit : n≤27) (bip : (relation G).Bipartite)
    (dense : (n-1)*(n-1)+4<4*G.edgeCount) (full : G.ContainsCycle n) :
    G.ContainsCycle 14 := by
  have density : TeamC14SeedPrelude.NearQuarter 0 (relation G) := by
    unfold TeamC14SeedPrelude.NearQuarter
    simpa [edge_count G] using dense
  obtain ⟨cycle,distinct,rim⟩ := (C12RimSplice.exact_iff G).mpr full
  have internal : (relation G).HasCycleAtLeast 15 := ⟨n,large,cycle,distinct,rim⟩
  exact (C12RimSplice.exact_iff G).mp
    (TeamC14Bipartite.bipartite (relation G) large density bip internal)

theorem on_boolean (base : Base15) :
    ∀ {n : Nat} (G : Graph n), 15≤n → n≤27 →
    ¬ (relation G).Bipartite → (n-1)*(n-1)+4<4*G.edgeCount →
    G.ContainsCycle n → G.ContainsCycle 14 := by
  classical
  intro n G large limit odd dense hamiltonian
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n=15
    · subst n
      exact base G odd dense hamiltonian
    by_contra avoid
    by_cases found : G.ContainsCycle (n-1)
    · obtain ⟨f,once,links⟩ := found
      let R : Rim G (n-1) := ⟨⟨f,once⟩,links⟩
      let J := G.induced R.vertices R.vertices.injective
      obtain ⟨a,range⟩ := C13HamiltonianPredecessors.one G (by omega) R
      have outside : a∉Set.range R.vertices := fun h=>(range a).mp h rfl
      have degree := SmallEvenOneOutside.cap 12 G R (by omega : n=(n-1)+1)
        (by omega) a outside avoid
      have payment := (brandtDescentFactSmall14% Erdos556External.C13BrandtDescent.remove_edge_count)
        G a R.vertices range
      have remDense : (n-1-1)*(n-1-1)+4<4*J.edgeCount :=
        Order144Arithmetic.preserve_after_low_degree_deletion
          (n:=n-1) (by omega) dense degree payment
      have hJ := identity_rim G R
      by_cases bip : (relation J).Bipartite
      · exact avoid (transport G R.vertices
          (dense_spanning_bipartite J (by omega) (by omega) bip remDense hJ))
      exact avoid (transport G R.vertices
        (ih (n-1) (by omega) J (by omega) (by omega) bip remDense hJ))
    obtain ⟨P⟩ := C13HamiltonianPredecessors.two G (by omega) hamiltonian found dense
    by_cases n74 : n=16
    · have cycle := C12RimSplice.exactRim G P.retained
      exact avoid (show G.ContainsCycle 14 from (show n-2=14 by omega) ▸ cycle)
    let J := G.induced P.retained.vertices P.retained.vertices.injective
    have remDense := C13HamiltonianPairRemainder.density G (by omega) P found odd dense
    have hJ := identity_rim G P.retained
    by_cases bip : (relation J).Bipartite
    · exact avoid (transport G P.retained.vertices
        (dense_spanning_bipartite J (by omega) (by omega) bip remDense hJ))
    exact avoid (transport G P.retained.vertices
      (ih (n-2) (by omega) J (by omega) (by omega) bip remDense hJ))

theorem hamiltonian (base : Base15) {n : Nat} (G : RamseyC9.Graph n)
    (large : 15≤n) (limit : n≤27) (density : TeamC14SeedPrelude.NearQuarter 0 G)
    (nonbip : ¬TeamC14SeedPrelude.BoolBipartite G) (full : ExteriorBlockReduction.ContainsExact G n) :
    ExteriorBlockReduction.ContainsExact G 14 := by
  classical
  let H := (teamBipartiteFactSmall14% Erdos556External.TeamC14Bipartite.boolean) G
  have same : relation H=G := by
    dsimp only [H,C12ShortCircumference.relation]
    cases G
    congr 1
    funext x y
    apply propext
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  have fullH : H.ContainsCycle n := (C12RimSplice.exact_iff H).mp (same.symm ▸ full)
  have odd : ¬(relation H).Bipartite := by
    rw [same]
    exact nonbip
  have denseH : (n-1)*(n-1)+4<4*H.edgeCount := by
    rw [←edge_count H,same]
    simpa [TeamC14SeedPrelude.NearQuarter] using density
  exact same ▸ (C12RimSplice.exact_iff H).mpr
    (on_boolean base H large limit odd denseH fullH)

#print axioms on_boolean
#print axioms hamiltonian
end Erdos556External.TeamC14Hamiltonian


/-! Private Erdős #556 collaboration under Christian Hissibini.
The two exterior vertices replace two actual consecutive rim vertices. -/
namespace Erdos556External.TeamC14Swap

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add)
set_option autoImplicit false

theorem replace (G : Graph 15) (R : Rim G 13) (a b : Fin 15)
    (different : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) (i : Fin 13)
    (left : (relation G).Adj (R.vertices i) a)
    (right : (relation G).Adj b (R.vertices (cycleStep i 3))) :
    ∃ T : Rim G 13, (R.vertices (cycleStep i 1))∉Set.range T.vertices ∧
      (R.vertices (cycleStep i 2))∉Set.range T.vertices := by
  let j₁ := cycleStep i 1
  let j₂ := cycleStep i 2
  let j₃ := cycleStep i 3
  have ij₁ : i≠j₁ := by
    intro e
    have h := congrArg Fin.val e
    change i.val=(i.val+1)%13 at h
    have := i.isLt
    omega
  have ij₂ : i≠j₂ := by
    intro e
    have h := congrArg Fin.val e
    change i.val=(i.val+2)%13 at h
    have := i.isLt
    omega
  have j₁j₂ : j₁≠j₂ := by
    intro e
    have h := congrArg Fin.val e
    change (i.val+1)%13=(i.val+2)%13 at h
    have := i.isLt
    omega
  have j₃j₁ : j₃≠j₁ := by
    intro e
    have h := congrArg Fin.val e
    change (i.val+3)%13=(i.val+1)%13 at h
    have := i.isLt
    omega
  have j₃j₂ : j₃≠j₂ := by
    intro e
    have h := congrArg Fin.val e
    change (i.val+3)%13=(i.val+2)%13 at h
    have := i.isLt
    omega
  have s₁ : cycleStep j₁ 1=j₂ := cycleStep_add i 1 1
  have s₂ : cycleStep j₂ 1=j₃ := cycleStep_add i 2 1
  have step_inj (x y : Fin 13) (h : cycleStep x 1=cycleStep y 1) : x=y := by
    apply Fin.ext
    have eq := congrArg Fin.val h
    change (x.val+1)%13=(y.val+1)%13 at eq
    have := x.isLt
    have := y.isLt
    omega
  let f (j : Fin 13) := if j=j₁ then a else if j=j₂ then b else R.vertices j
  have old_ne_a (j : Fin 13) : R.vertices j≠a := fun e=>ao ⟨j,e⟩
  have old_ne_b (j : Fin 13) : R.vertices j≠b := fun e=>bo ⟨j,e⟩
  have inj : Function.Injective f := by
    intro x y same
    by_cases x1 : x=j₁ <;> by_cases x2 : x=j₂ <;>
      by_cases y1 : y=j₁ <;> by_cases y2 : y=j₂
    all_goals
      simp only [f,j₁j₂.symm,x1,x2,y1,y2,ite_true,ite_false] at same
      first
      | exact (j₁j₂ (x1.symm.trans x2)).elim
      | exact (j₁j₂ (y1.symm.trans y2)).elim
      | exact x1.trans y1.symm
      | exact x2.trans y2.symm
      | exact (different same).elim
      | exact (different same.symm).elim
      | exact (old_ne_a _ same).elim
      | exact (old_ne_a _ same.symm).elim
      | exact (old_ne_b _ same).elim
      | exact (old_ne_b _ same.symm).elim
      | exact R.vertices.injective same
  have next (j : Fin 13) : (relation G).Adj (f j) (f (cycleStep j 1)) := by
    by_cases ji : j=i
    · subst j
      simpa only [f,ij₁,ij₂,ite_false,show cycleStep i 1=j₁ from rfl,ite_true] using left
    by_cases j1 : j=j₁
    · subst j
      simpa only [f,s₁,j₁j₂.symm,ite_true,ite_false] using ab
    by_cases j2 : j=j₂
    · subst j
      simpa only [f,s₂,j₁j₂.symm,j₃j₁,j₃j₂,ite_true,ite_false] using right
    have n1 : cycleStep j 1≠j₁ := fun e=>ji (step_inj j i e)
    have n2 : cycleStep j 1≠j₂ := fun e=>j1 (step_inj j j₁ (e.trans s₁.symm))
    have adj : (relation G).Adj (R.vertices j) (R.vertices (cycleStep j 1)) :=
      R.follows j _ rfl
    simpa only [f,j1,j2,n1,n2,ite_false] using adj
  let T : Rim G 13 := ⟨⟨f,inj⟩,fun x y hy=>by
    have eq : y=cycleStep x 1 := Fin.ext hy
    subst y
    exact next x⟩
  refine ⟨T,?_,?_⟩
  · rintro ⟨j,h⟩
    change f j=R.vertices j₁ at h
    by_cases j1 : j=j₁ <;> by_cases j2 : j=j₂
    all_goals
      simp only [f,j₁j₂.symm,j1,j2,ite_true,ite_false] at h
      first
      | exact old_ne_a _ h.symm
      | exact old_ne_b _ h.symm
      | exact j1 (R.vertices.injective h)
  · rintro ⟨j,h⟩
    change f j=R.vertices j₂ at h
    by_cases j1 : j=j₁ <;> by_cases j2 : j=j₂
    all_goals
      simp only [f,j₁j₂.symm,j1,j2,ite_true,ite_false] at h
      first
      | exact old_ne_a _ h.symm
      | exact old_ne_b _ h.symm
      | exact j2 (R.vertices.injective h)

#print axioms replace

/-- Total degree of the two physical omissions of a 13-cycle. -/
noncomputable def pairWeight (G : Graph 15) (a b : Fin 15) : Nat :=
  (relation G).degreeIn (List.finRange 15) a + (relation G).degreeIn (List.finRange 15) b

def Maximal (G : Graph 15) (P : C13HamiltonianPredecessors.Two G) : Prop :=
  ∀ Q : C13HamiltonianPredecessors.Two G, pairWeight G Q.first Q.second ≤
    pairWeight G P.first P.second

theorem recruit_maximal (G : Graph 15) (hamiltonian : G.ContainsCycle 15)
    (absent : ¬G.ContainsCycle 14) (dense : 14*14+4<4*G.edgeCount) :
    ∃ P : C13HamiltonianPredecessors.Two G, Maximal G P := by
  classical
  obtain ⟨P⟩ := C13HamiltonianPredecessors.two G (by omega) hamiltonian absent dense
  let admissible (w : Nat) := ∃ P : C13HamiltonianPredecessors.Two G,
    pairWeight G P.first P.second=w
  have witness : admissible (pairWeight G P.first P.second) := ⟨P,rfl⟩
  have bound (a b : Fin 15) : pairWeight G a b≤30 := by
    have ca := List.countP_le_length (p:=fun v=>decide ((relation G).Adj a v))
      (l:=List.finRange 15)
    have cb := List.countP_le_length (p:=fun v=>decide ((relation G).Adj b v))
      (l:=List.finRange 15)
    rw [List.length_finRange] at ca cb
    change (relation G).degreeIn (List.finRange 15) a≤15 at ca
    change (relation G).degreeIn (List.finRange 15) b≤15 at cb
    unfold pairWeight
    omega
  obtain ⟨M,top⟩ := Nat.findGreatest_spec (P:=admissible) (bound P.first P.second) witness
  refine ⟨M,fun Q=>?_⟩
  rw [top]
  exact Nat.le_findGreatest (P:=admissible) (bound Q.first Q.second) ⟨Q,rfl⟩

theorem maximal_swap (G : Graph 15) (P : C13HamiltonianPredecessors.Two G)
    (maximal : Maximal G P) (i : Fin 13)
    (x y : Fin 15) (different : x≠y)
    (xOff : x∉Set.range P.retained.vertices) (yOff : y∉Set.range P.retained.vertices)
    (xy : (relation G).Adj x y)
    (left : (relation G).Adj (P.retained.vertices i) x)
    (right : (relation G).Adj y (P.retained.vertices (cycleStep i 3))) :
    pairWeight G (P.retained.vertices (cycleStep i 1)) (P.retained.vertices (cycleStep i 2))
      ≤ pairWeight G P.first P.second := by
  set u := P.retained.vertices (cycleStep i 1)
  set v := P.retained.vertices (cycleStep i 2)
  by_contra! h
  obtain ⟨T,uOff,vOff⟩ := replace G P.retained x y different xOff yOff xy i left right
  have uv : (relation G).Adj u v := P.retained.follows _ _ (congrArg Fin.val (cycleStep_add i 1 1).symm)
  have lower : 15-3 ≤ pairWeight G u v := by
    have p := P.lower
    change 15-3 ≤ pairWeight G P.first P.second at p
    omega
  exact (Nat.not_le_of_lt h) (maximal
    ⟨T,u,v,fun e=>(relation G).loopless u (e.symm ▸ uv),uv,uOff,vOff,lower⟩)

#print axioms recruit_maximal
#print axioms maximal_swap


end Erdos556External.TeamC14Swap


/-! Private Erdős #556 collaboration under Christian Hissibini.
Degree count on the retained (cyclic) 13 vertices of a predecessor pair. -/
namespace Erdos556External.TeamC14PairCount

open Finset
open scoped BigOperators

abbrev I := ZMod 13

def shift (S : Finset I) (k : I) : Finset I :=
  S.map (Equiv.addRight k).toEmbedding

theorem shifted {S : Finset I} {k x : I} : x ∈ shift S k ↔ x-k ∈ S := by
  simp only [shift,mem_map,Equiv.toEmbedding_apply]
  change (∃ y∈S, y+k=x) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨x-k, hx, sub_add_cancel _ _⟩

@[simp] theorem shift_card (S : Finset I) (k : I) : (shift S k).card = S.card :=
  card_map _

@[simp] theorem shift_zero (S : Finset I) : shift S 0 = S := by
  ext x
  simp [shifted]

theorem shift_add (S : Finset I) (j k : I) : shift (shift S j) k = shift S (j+k) := by
  ext x
  simp [shifted, sub_sub, add_comm]

theorem disjoint_shift {S T : Finset I} (h : Disjoint S T) (k : I) :
    Disjoint (shift S k) (shift T k) := by
  rw [disjoint_left] at ⊢ h
  exact fun _ x y => h (shifted.mp x) (shifted.mp y)

theorem card_bound (S : Finset I) : S.card ≤ 13 := by
  simpa [ZMod.card] using card_le_univ S

theorem card_independent {S : Finset I} (h : Disjoint S (shift S 1)) :
    S.card≤6 := by
  have b := card_bound (S ∪ shift S 1)
  rw [card_union_of_disjoint h, shift_card] at b
  omega

def exchangeable (A B : Finset I) : Finset I :=
  (A ∩ shift B (-3)) ∪ (B ∩ shift A (-3))

theorem exchange_bound {A B : Finset I}
    (ha : Disjoint A (shift A 1)) (hb : Disjoint B (shift B 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A) :
    5*(A.card+B.card) ≤ 39+2*(exchangeable A B).card := by
  apply CyclicExchange.exchange_bound
  · exact fun i hi hj=>disjoint_left.mp ha hj (shifted.mpr (by simpa using hi))
  · exact fun i hi hj=>disjoint_left.mp hb hj (shifted.mpr (by simpa using hi))
  · exact fun i hi hj=>disjoint_left.mp ab (shifted.mpr (by simpa using hi)) hj
  · exact fun i hi hj=>disjoint_left.mp ba (shifted.mpr (by simpa using hi)) hj
  · intro i
    simp only [exchangeable,mem_union,mem_inter,shifted,sub_neg_eq_add]

#print axioms exchange_bound

theorem low_sum_cap {A B : Finset I} {deg : I→Nat}
    (ha : Disjoint A (shift A 1)) (hb : Disjoint B (shift B 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A)
    (mass : A.card+B.card=10)
    (general : ∀ i, deg (i+1)+deg (i+2)≤15)
    (cheap : ∀ i ∈ exchangeable A B, deg (i+1)+deg (i+2)≤12) :
    2*((∑ i, deg i)+12)≤202 := by
  classical
  let S := exchangeable A B
  have c : 6≤S.card := by
    have key := exchange_bound ha hb ab ba
    change 5*(A.card+B.card)≤39+2*S.card at key
    omega
  let f : I→Nat := fun i=>deg (i+1)+deg (i+2)
  have low : ∑ i ∈ S, f i ≤ S.card * 12 := by
    calc
      ∑ i ∈ S, f i ≤ ∑ _ ∈ S, 12 := sum_le_sum cheap
      _ = _ := sum_const_nat (fun _ _=>rfl)
  have high : ∑ i ∈ Sᶜ, f i ≤ (13-S.card)*15 := by
    calc
      ∑ i ∈ Sᶜ, f i ≤ ∑ _ ∈ Sᶜ, 15 := sum_le_sum (fun i _=>general i)
      _ = _ := by rw [sum_const_nat (fun _ _=>rfl),card_compl,ZMod.card]
  have part := sum_sdiff (f:=f) (subset_univ S)
  rw [show (Finset.univ \ S) = Sᶜ from rfl] at part
  have shift1 := Equiv.sum_comp (Equiv.addRight (1:I)) deg
  have shift2 := Equiv.sum_comp (Equiv.addRight (2:I)) deg
  have total : ∑ i, f i = 2*∑ i, deg i := by
    dsimp only [f]
    rw [sum_add_distrib]
    change (∑ i, deg (i+1)) + (∑ i, deg (i+2)) = _
    change (∑ i, deg (i+1)) = _ at shift1
    change (∑ i, deg (i+2)) = _ at shift2
    rw [shift1,shift2]
    omega
  rw [total] at part
  have := card_bound S
  omega

#print axioms low_sum_cap

end Erdos556External.TeamC14PairCount


/-! Private Erdős #556 collaboration under Christian Hissibini.
The extremal contact pattern on 13 vertices and its exact finite sums. -/
namespace Erdos556External.TeamC14PairCount

open Finset
open scoped BigOperators

def maximumIndependent : Finset I :=
  univ.filter fun i=>i.val<12 ∧ i.val%2=0

def oppositeMax : Finset I :=
  (shift maximumIndependent 2 ∪ shift maximumIndependent (-2))ᶜ

theorem cardinalities :
    maximumIndependent.card=6 ∧ oppositeMax.card=5 ∧
    (exchangeable maximumIndependent oppositeMax).card=8 := by
  decide

theorem classify (A : Finset I) (ha : Disjoint A (shift A 1)) (max : A.card=6) :
    ∃ d : I, shift A d = maximumIndependent := by
  have na : (A ∪ shift A 1)ᶜ.card = 1 := by
    rw [card_compl,ZMod.card,card_union_of_disjoint ha,shift_card,max]
  obtain ⟨p,hp⟩ := card_eq_one.mp na
  let d : I := 12-p
  let T := shift A d
  have ht : Disjoint T (shift T 1) := by
    dsimp only [T]
    rw [shift_add, add_comm d 1, ←shift_add]
    exact disjoint_shift ha d
  have hgap (x : I) : (x∉T ∧ x∉shift T 1) ↔ x=12 := by
    have h : x-d ∈ (A ∪ shift A 1)ᶜ ↔ x-d=p := by rw [hp,mem_singleton]
    rw [mem_compl,mem_union,not_or,shifted] at h
    rw [show x-d-1=x-1-d by rw [sub_sub,sub_sub,add_comm d 1]] at h
    change (x∉shift A d ∧ x∉shift (shift A d) 1) ↔ _
    rw [shifted,shifted,shifted,h]
    dsimp only [d]
    rw [sub_eq_iff_eq_add,add_sub_cancel]
  have band : ∀ (k : Nat), k<12 → ((k:I) ∈ T ↔ k%2=0) := by
    intro k
    induction k with
    | zero =>
      intro _
      have absent := ((hgap 12).mpr rfl).1
      have s0 : (0:I)∉shift T 1 := by
        rw [shifted,show (0:I)-1=12 by decide]
        exact absent
      have t0 : (0:I)∈T := by
        by_contra h
        have contra := (hgap 0).mp ⟨h,s0⟩
        exact (by decide : (0:I)≠12) contra
      simp [t0]
    | succ k ih =>
      intro hk
      have prev := ih (by omega)
      have noGap : (↑(k+1):I) ≠ 12 := by
        intro contra
        have val := congrArg ZMod.val contra
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k+1<13)] at val
        change k+1=12 at val
        omega
      have s : (↑(k+1):I) ∈ shift T 1 ↔ (k:I)∈T := by
        rw [shifted,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      have flip : (↑(k+1):I) ∈ T ↔ (k:I)∉T := by
        refine ⟨fun y x=>(disjoint_left.mp ht y) (s.mpr x),fun x=>?_⟩
        by_contra y
        exact noGap ((hgap _).mp ⟨y,fun w=>x (s.mp w)⟩)
      have parity : ¬ k%2=0 ↔ (k+1)%2=0 := by omega
      exact flip.trans ((not_congr prev).trans parity)
  refine ⟨d,?_⟩
  change T = _
  ext x
  simp only [maximumIndependent,mem_filter,mem_univ,true_and]
  have z := ZMod.val_lt x
  by_cases small : x.val<12
  · have out := band x.val small
    rw [ZMod.natCast_zmod_val] at out
    exact out.trans (and_iff_right small).symm
  have edge : x = 12 := by
    rw [←ZMod.natCast_zmod_val x]
    exact congrArg (fun k : Nat=>(k:I)) (by omega : x.val=12)
  simp [edge,((hgap 12).mpr rfl).1]
  decide

theorem translate_disjoint {A B : Finset I} {s d : I}
    (h : Disjoint (shift A s) B) : Disjoint (shift (shift A d) s) (shift B d) := by
  rw [shift_add, add_comm d s, ←shift_add]
  exact disjoint_shift h d

theorem upper_pair {A B : Finset I} (ha : Disjoint A (shift A 1))
    (hb : Disjoint B (shift B 1))
    (plus : Disjoint (shift A 2) B) (minus : Disjoint (shift A (-2)) B) :
    A.card+B.card≤11 := by
  by_contra h
  have a := card_independent ha
  have b := card_independent hb
  obtain ⟨d,hd⟩ := classify A ha (by omega)
  have p := translate_disjoint (d:=d) plus
  have q := translate_disjoint (d:=d) minus
  rw [hd] at p q
  have le : shift B d ⊆ oppositeMax := by
    intro x hx
    rw [oppositeMax,mem_compl,mem_union]
    exact fun y=>y.elim (fun h=>(disjoint_left.mp p h) hx)
      (fun h=>(disjoint_left.mp q h) hx)
  have cap := card_le_card le
  rw [shift_card,cardinalities.2.1] at cap
  omega

theorem normalize_high {A B : Finset I} (ha : Disjoint A (shift A 1))
    (hb : Disjoint B (shift B 1))
    (plus : Disjoint (shift A 2) B) (minus : Disjoint (shift A (-2)) B)
    (mass : A.card+B.card=11) :
    (∃ d : I, shift A d = maximumIndependent ∧ shift B d = oppositeMax) ∨
    (∃ d : I, shift B d = maximumIndependent ∧ shift A d = oppositeMax) := by
  have normalize : ∀ P Q : Finset I,
      Disjoint P (shift P 1) → P.card=6 → Q.card=5 →
      Disjoint (shift P 2) Q → Disjoint (shift P (-2)) Q →
      ∃ d : I, shift P d = maximumIndependent ∧ shift Q d = oppositeMax := by
    intro P Q hi cp cq plus minus
    obtain ⟨d,hd⟩ := classify P hi cp
    have p := translate_disjoint (d:=d) plus
    have q := translate_disjoint (d:=d) minus
    rw [hd] at p q
    have le : shift Q d ⊆ oppositeMax := by
      intro x hx
      rw [oppositeMax,mem_compl,mem_union]
      exact fun y=>y.elim (fun h=>(disjoint_left.mp p h) hx)
        (fun h=>(disjoint_left.mp q h) hx)
    refine ⟨d,hd,eq_of_subset_of_card_le le ?_⟩
    rw [shift_card,cardinalities.2.1,cq]
  have a := card_independent ha
  have b := card_independent hb
  by_cases a30 : A.card=6
  · exact Or.inl (normalize A B ha a30 (by omega) plus minus)
  right
  have p := (translate_disjoint (d:=(2:I)) minus).symm
  have q := (translate_disjoint (d:=(-2:I)) plus).symm
  rw [shift_add,show (2:I)+(-2)=0 by decide,shift_zero] at p
  rw [shift_add,show (-2:I)+2=0 by decide,shift_zero] at q
  exact normalize B A hb (by omega) (by omega) p q

def nearGap : Finset I := {9,10,11}

set_option maxRecDepth 2048 in
theorem computed_partition :
    Disjoint nearGap (exchangeable maximumIndependent oppositeMax) ∧ nearGap.card=3 := by
  decide

theorem high_sum_cap {deg : I→Nat}
    (general : ∀ i, deg (i+1)+deg (i+2)≤15)
    (cheap : ∀ i ∈ exchangeable maximumIndependent oppositeMax, deg (i+1)+deg (i+2)≤13)
    (improved : ∀ i ∈ nearGap, deg (i+1)+deg (i+2)≤14) :
    2*((∑ i, deg i)+13)≤202 := by
  classical
  let S := exchangeable maximumIndependent oppositeMax
  let T := nearGap
  let f : I→Nat := fun i=>deg (i+1)+deg (i+2)
  have low : ∑ i ∈ S, f i ≤ S.card * 13 := by
    calc
      ∑ i ∈ S, f i ≤ ∑ _ ∈ S, 13 := sum_le_sum cheap
      _ = _ := sum_const_nat (fun _ _=>rfl)
  have med : ∑ i ∈ T, f i ≤ T.card * 14 := by
    calc
      ∑ i ∈ T, f i ≤ ∑ _ ∈ T, 14 := sum_le_sum improved
      _ = _ := sum_const_nat (fun _ _=>rfl)
  have high : ∑ i ∈ (S∪T)ᶜ, f i ≤ (13-(S∪T).card)*15 := by
    calc
      ∑ i ∈ (S∪T)ᶜ, f i ≤ ∑ _ ∈ (S∪T)ᶜ, 15 := sum_le_sum (fun i _=>general i)
      _ = _ := by rw [sum_const_nat (fun _ _=>rfl),card_compl,ZMod.card]
  have disj : Disjoint S T := computed_partition.1.symm
  rw [card_union_of_disjoint disj] at high
  have p := sum_sdiff (f:=f) (subset_univ (S∪T))
  change (∑ i ∈ (S∪T)ᶜ, f i) + (∑ i ∈ S∪T, f i) = _ at p
  rw [sum_union disj] at p
  have shift1 := Equiv.sum_comp (Equiv.addRight (1:I)) deg
  have shift2 := Equiv.sum_comp (Equiv.addRight (2:I)) deg
  have total : ∑ i, f i = 2*∑ i, deg i := by
    dsimp only [f]
    rw [sum_add_distrib]
    change (∑ i, deg (i+1)) + (∑ i, deg (i+2)) = _
    change (∑ i, deg (i+1)) = _ at shift1
    change (∑ i, deg (i+2)) = _ at shift2
    rw [shift1,shift2]
    omega
  rw [total] at p
  have cs : S.card=8 := cardinalities.2.2
  have ct : T.card=3 := computed_partition.2
  rw [cs] at low
  rw [ct] at med
  rw [cs,ct] at high
  omega

#print axioms upper_pair
#print axioms normalize_high
#print axioms high_sum_cap

end Erdos556External.TeamC14PairCount


/-! Private Erdős #556 collaboration under Christian Hissibini.
A physical Hamiltonian rim by inserting the adjacent exterior pair. -/
namespace Erdos556External.TeamC14Insert

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add cycleRotation_injective)
open ExteriorBlockReduction (ContainsExact)
set_option autoImplicit false

def labels (G : Graph 15) (R : Rim G 13) (i : Fin 13) (a b : Fin 15)
    (j : Fin 15) : Fin 15 :=
  if j.val<13 then R.vertices (cycleStep (cycleStep i 1) j.val)
  else if j.val=13 then a else b

theorem insert (G : Graph 15) (R : Rim G 13) (i : Fin 13) (a b : Fin 15)
    (different : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b)
    (left : (relation G).Adj (R.vertices i) a)
    (right : (relation G).Adj b (R.vertices (cycleStep i 1))) :
    ∃ W : Rim G 15, ∀ j,W.vertices j=labels G R i a b j := by
  let f := labels G R i a b
  let pivot := cycleStep i 1
  have old_ne_a (j : Fin 13) : R.vertices j≠a := fun e=>ao ⟨j,e⟩
  have old_ne_b (j : Fin 13) : R.vertices j≠b := fun e=>bo ⟨j,e⟩
  have inj : Function.Injective f := by
    intro x y same
    have hx := x.isLt
    have hy := y.isLt
    by_cases x0 : x.val<13 <;> by_cases y0 : y.val<13
    · have eq : R.vertices (cycleStep pivot x.val)=R.vertices (cycleStep pivot y.val) := by
        simpa only [f,labels,x0,y0,ite_true] using same
      have eq' : (⟨x.val,x0⟩ : Fin 13)=⟨y.val,y0⟩ :=
        cycleRotation_injective pivot (R.vertices.injective eq)
      exact Fin.ext (congrArg (fun i : Fin 13=>i.val) eq')
    · by_cases y1 : y.val=13
      · have eq : R.vertices (cycleStep pivot x.val)=a := by
          simpa only [f,labels,x0,y0,y1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_a _ eq).elim
      · have eq : R.vertices (cycleStep pivot x.val)=b := by
          simpa only [f,labels,x0,y0,y1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_b _ eq).elim
    · by_cases x1 : x.val=13
      · have eq : a=R.vertices (cycleStep pivot y.val) := by
          simpa only [f,labels,x0,y0,x1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_a _ eq.symm).elim
      · have eq : b=R.vertices (cycleStep pivot y.val) := by
          simpa only [f,labels,x0,y0,x1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_b _ eq.symm).elim
    by_cases x1 : x.val=13 <;> by_cases y1 : y.val=13
    · exact Fin.ext (by omega)
    · exact (different (by simpa only [f,labels,x0,y0,x1,y1,ite_true,ite_false,Nat.lt_irrefl] using same)).elim
    · exact (different ((by simpa only [f,labels,x0,y0,x1,y1,ite_true,ite_false,Nat.lt_irrefl] using same) :
        b=a).symm).elim
    · exact Fin.ext (by omega)
  have next (j : Fin 15) : (relation G).Adj (f j) (f (cycleStep j 1)) := by
    let k := cycleStep j 1
    have jLt := j.isLt
    have kval : k.val=(j.val+1)%15 := rfl
    by_cases interior : j.val<12
    · have ks : k.val=j.val+1 := by rw [kval,Nat.mod_eq_of_lt (by omega)]
      have kl : k.val<13 := by omega
      have jl : j.val<13 := by omega
      have adj : (relation G).Adj (R.vertices (cycleStep pivot j.val))
          (R.vertices (cycleStep pivot (j.val+1))) := by
        rw [←cycleStep_add]
        exact R.follows _ _ rfl
      change (relation G).Adj (f j) (f k)
      have bound : j.val+1<13 := by omega
      simpa only [f,labels,jl,kl,ite_true,ks,bound] using adj
    by_cases at70 : j.val=12
    · have kl : k.val=13 := by rw [kval,at70]
      have fj : f j=R.vertices i := by
        have jl : j.val<13 := by omega
        dsimp only [f,labels]
        rw [ite_eq_left jl,at70,show cycleStep (cycleStep i 1) 12=cycleStep i 13 from cycleStep_add i 1 12]
        congr 1
        apply Fin.ext
        change (i.val+13)%13=i.val
        rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
      have fk : f k=a := by simp [f,labels,kl]
      change (relation G).Adj (f j) (f k)
      rwa [fj,fk]
    by_cases at71 : j.val=13
    · have kl : k.val=14 := by rw [kval,at71]
      change (relation G).Adj (f j) (f k)
      simpa [f,labels,at71,kl] using ab
    have at72 : j.val=14 := by omega
    have kl : k.val=0 := by rw [kval,at72]
    have zero : cycleStep (cycleStep i 1) 0=cycleStep i 1 := Fin.ext (by
      change (pivot.val+0)%13=pivot.val
      rw [Nat.add_zero,Nat.mod_eq_of_lt pivot.isLt])
    change (relation G).Adj (f j) (f k)
    simpa [f,labels,at72,kl,zero] using right
  exact ⟨⟨⟨f,inj⟩,fun j k step=>by
    have eq : k=cycleStep j 1 := Fin.ext step
    subst k
    exact next j⟩,fun _=>rfl⟩

macro "teamC64DegreeFactSmall14%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BrandtNine name.getId))

theorem rim_degree (G : Graph 15) (W : Rim G 15) (avoid : ¬G.ContainsCycle 14)
    (s : Fin 15) :
    let u := W.vertices (cycleStep s 14)
    let v := W.vertices s
    let weight := (relation G).degreeIn (List.finRange 15) u +
      (relation G).degreeIn (List.finRange 15) v
    weight≤15 ∧
      (15≤weight → (relation G).Adj u (W.vertices (cycleStep s 11)) ∧
        (relation G).Adj v (W.vertices (cycleStep s 3))) := by
  dsimp only
  let K := (relation G).induced W.vertices
  have rim (i : Fin 15) : K.Adj i (cycleStep i 1) := W.follows _ _ rfl
  have no : ¬ContainsExact K 14 := by
    rintro ⟨f,inj,path⟩
    exact avoid ((C12RimSplice.exact_iff G).mp ⟨W.vertices∘f,W.vertices.injective.comp inj,path⟩)
  have weight (i : Fin 15) : K.degreeIn (List.finRange 15) i=
      (relation G).degreeIn (List.finRange 15) (W.vertices i) :=
    (teamC64DegreeFactSmall14% RamseyC9.Graph.degreeIn_spanning_labels) (relation G)
      W.vertices W.vertices.injective i
  have result := (HFSAdjacentChords.adjacent_chords K (by omega) rim no s)
  dsimp only at result
  have zero : cycleStep s 0=s := Fin.ext (by
    change (s.val+0)%15=s.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt s.isLt])
  rw [zero,weight,weight] at result
  exact ⟨result.1,result.2.1⟩

#print axioms insert
#print axioms rim_degree

end Erdos556External.TeamC14Insert



/-! Private Erdős #556 collaboration under Christian Hissibini.
Transport the physical 13-rim and its degrees to the cyclic contact-count module. -/
namespace Erdos556External.TeamC14Contacts

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add)
open TeamC14PairCount
open Finset
open scoped BigOperators
set_option autoImplicit false

def index (j : I) : Fin 13 := ⟨j.val,ZMod.val_lt j⟩

def label (j : Fin 13) : I := (j.val:I)

theorem index_label (j : Fin 13) : index (label j)=j := by
  apply Fin.ext
  change (↑j.val:I).val=j.val
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt]

theorem label_index (j : I) : label (index j)=j := ZMod.natCast_zmod_val j

def coords : I ≃ Fin 13 := ⟨index,label,label_index,index_label⟩

theorem index_step (j : I) (k : Nat) : cycleStep (index j) k=index (j+k) := by
  apply Fin.ext
  change (j.val+k)%13=(j+(k:I)).val
  rw [ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]

noncomputable def contacts (G : Graph 15) (R : Rim G 13) (a : Fin 15) : Finset I := by
  classical
  exact univ.filter fun i=>(relation G).Adj a (R.vertices (index i))

theorem touches {G : Graph 15} {R : Rim G 13} {a : Fin 15} {i : I} :
    i ∈ contacts G R a ↔ (relation G).Adj a (R.vertices (index i)) := by
  classical
  simp [contacts]

macro "teamC64OutsideFactSmall14%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13HamiltonianOutsidePair name.getId))

theorem corresponding (G : Graph 15) (R : Rim G 13) (a : Fin 15) :
    contacts G R a =
      ((teamC64OutsideFactSmall14% Erdos556External.C13HamiltonianOutsidePair.touches) G R a).map
        coords.symm.toEmbedding := by
  classical
  ext j
  rw [touches,mem_map]
  constructor
  · intro h
    refine ⟨index j,?_,label_index j⟩
    exact (teamC64OutsideFactSmall14% Erdos556External.C13HamiltonianOutsidePair.contact).mpr h
  rintro ⟨i,h,e⟩
  change label i=j at e
  rw [←e,index_label]
  exact (teamC64OutsideFactSmall14% Erdos556External.C13HamiltonianOutsidePair.contact).mp h

theorem separated (G : Graph 15) (R : Rim G 13) (a : Fin 15)
    (off : a∉Set.range R.vertices) (avoid : ¬G.ContainsCycle 14) :
    Disjoint (contacts G R a) (shift (contacts G R a) 1) := by
  rw [disjoint_left]
  intro i atI prev
  have h := (teamC64OutsideFactSmall14% Erdos556External.C13HamiltonianOutsidePair.noNext)
    G R (by decide) a off avoid
  let j := i-1
  have atJ : j∈contacts G R a := shifted.mp prev
  have p : cycleStep (index j) 1=index i := by
    rw [index_step]
    change index ((i-1)+1)=index i
    rw [sub_add_cancel]
  have jContact := (teamC64OutsideFactSmall14% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp atJ)
  have iContact := (teamC64OutsideFactSmall14% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp atI)
  exact h _ jContact (p.symm ▸ iContact)

theorem cross (G : Graph 15) (R : Rim G 13) (a b : Fin 15)
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) (avoid : ¬G.ContainsCycle 14) :
    Disjoint (shift (contacts G R a) 2) (contacts G R b) := by
  rw [disjoint_left]
  intro i fromA fromB
  have h := (teamC64OutsideFactSmall14% Erdos556External.C13HamiltonianOutsidePair.noTwo)
    G R (by decide) a b diff ao bo ab avoid
  let j := i-2
  have atJ : j∈contacts G R a := shifted.mp fromA
  have p : cycleStep (index j) 2=index i := by
    rw [index_step]
    change index ((i-2)+2)=index i
    rw [sub_add_cancel]
  have jContact := (teamC64OutsideFactSmall14% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp atJ)
  have iContact := (teamC64OutsideFactSmall14% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp fromB)
  exact h _ jContact (p.symm ▸ iContact)

noncomputable def deg (G : Graph 15) (x : Fin 15) : Nat :=
  (relation G).degreeIn (List.finRange 15) x

noncomputable def rimDeg (G : Graph 15) (R : Rim G 13) (i : I) : Nat :=
  deg G (R.vertices (index i))

theorem weight_eq (G : Graph 15) (R : Rim G 13) (a b : Fin 15)
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) :
    TeamC14Swap.pairWeight G a b=(contacts G R a).card+(contacts G R b).card+2 := by
  classical
  let H := relation G
  have all := (teamC64OutsideFactSmall14% Erdos556External.C13HamiltonianOutsidePair.range_plus_two)
    G R (by decide) a b diff ao bo
  have payment (x : Fin 15) (p : H.degreeIn [a,b] x=1) :
    deg G x=(contacts G R x).card+1 := by
    have list := all.countP_eq (fun z=>decide (H.Adj x z))
    change deg G x=H.degreeIn ([a,b]++(List.finRange 13).map R.vertices) x at list
    rw [list,H.degreeIn_append,p]
    change 1+(relation G).degreeIn ((List.finRange 13).map R.vertices) x=_
    rw [(teamC64OutsideFactSmall14% Erdos556External.C13HamiltonianOutsidePair.degree) G R x,
      corresponding,card_map,Nat.add_comm]
  have pa := payment a (by simp [RamseyC9.Graph.degreeIn, H.loopless a, show H.Adj a b from ab])
  have pb := payment b (by simp [RamseyC9.Graph.degreeIn, H.loopless b,
    show H.Adj b a from H.symmetric ab])
  change deg G a+deg G b=_
  omega

theorem edge_sum (G : Graph 15) (R : Rim G 13) (a b : Fin 15)
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices) :
    2*G.edgeCount = (∑ i, rimDeg G R i) + TeamC14Swap.pairWeight G a b := by
  classical
  let H := relation G
  have all := (teamC64OutsideFactSmall14% Erdos556External.C13HamiltonianOutsidePair.range_plus_two)
    G R (by decide) a b diff ao bo
  have sum := (all.map (deg G)).sum_eq
  rw [List.map_append,List.sum_append,List.map_map] at sum
  have handshake := H.degree_sum (List.finRange 15)
  rw [H.edgeCountIn_finRange] at handshake
  change ((List.finRange 15).map (deg G)).sum=2*H.edgeCount at handshake
  rw [show H.edgeCount=G.edgeCount from edge_count G] at handshake
  have fin : ((List.finRange 13).map (deg G ∘ R.vertices)).sum =
      ∑ i : Fin 13, (deg G ∘ R.vertices) i := by
    rw [sum_list_map_count]
    have cover : (List.finRange 13).toFinset=univ := by ext i;simp
    have one (i : Fin 13) : List.count i (List.finRange 13)=1 :=
      List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange _)
    simp [cover,one]
  have zz := coords.sum_comp (deg G ∘ R.vertices)
  change (∑ i, rimDeg G R i)=_ at zz
  rw [handshake,fin,←zz] at sum
  change 2*G.edgeCount=deg G a+deg G b+0+(∑ i, rimDeg G R i) at sum
  change 2*G.edgeCount=(_ : Nat)+ (deg G a+deg G b)
  omega

theorem cheap (G : Graph 15) (P : C13HamiltonianPredecessors.Two G)
    (maximal : TeamC14Swap.Maximal G P) (i : I)
    (exchange : i∈exchangeable (contacts G P.retained P.first) (contacts G P.retained P.second)) :
    rimDeg G P.retained (i+1)+rimDeg G P.retained (i+2)≤
      TeamC14Swap.pairWeight G P.first P.second := by
  have eq1 : cycleStep (index i) 1=index (i+1) := index_step i 1
  have eq2 : cycleStep (index i) 2=index (i+2) := index_step i 2
  have eq3 : cycleStep (index i) 3=index (i+3) := index_step i 3
  have contact3 (x : Fin 15) : i∈shift (contacts G P.retained x) (-3) →
      (relation G).Adj x (P.retained.vertices (cycleStep (index i) 3)) := by
    intro h
    rw [eq3]
    apply touches.mp
    simpa only [sub_neg_eq_add] using shifted.mp h
  have go (x y : Fin 15) (d : x≠y) (xo : x∉Set.range P.retained.vertices)
      (yo : y∉Set.range P.retained.vertices) (xy : (relation G).Adj x y)
      (onx : i∈contacts G P.retained x) (ony : i∈shift (contacts G P.retained y) (-3)) :=
    TeamC14Swap.maximal_swap G P maximal (index i) x y d xo yo xy
      ((relation G).symmetric (touches.mp onx)) (contact3 y ony)
  rw [exchangeable,mem_union,mem_inter,mem_inter] at exchange
  rcases exchange with h|h
  · have o := go P.first P.second P.different P.freshFirst P.freshSecond P.edge h.1 h.2
    rw [eq1,eq2] at o
    exact o
  have o := go P.second P.first P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) h.1 h.2
  rw [eq1,eq2] at o
  exact o

#print axioms edge_sum
#print axioms weight_eq
#print axioms cheap

end Erdos556External.TeamC14Contacts



/-! Private Erdős #556 collaboration under Christian Hissibini.
The actual Hamiltonian insertions in the order-15 boundary argument. -/
namespace Erdos556External.TeamC14InsertBounds

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open TeamC14PairCount TeamC14Contacts TeamC14Insert
open Finset
set_option autoImplicit false

theorem intersection_lower {A B : Finset I}
    (ha : Disjoint A (shift A 1)) (ab : Disjoint (shift A 2) B) :
    2*A.card+B.card≤13+(shift A 1∩B).card := by
  have p := disjoint_shift ha 1
  rw [shift_add,show (1:I)+1=2 by decide] at p
  have cover : shift A 1∪B ⊆ (shift A 2)ᶜ := by
    intro j h
    rw [mem_union] at h
    rw [mem_compl]
    exact fun bad=>h.elim (fun good=>(disjoint_left.mp p good) bad)
      (fun good=>(disjoint_left.mp ab bad) good)
  have lower := card_le_card cover
  have mass := card_union_add_card_inter (shift A 1) B
  rw [card_compl,ZMod.card,shift_card] at lower
  rw [shift_card] at mass
  have := card_independent ha
  omega

theorem with_slot (G : Graph 15) (R : Rim G 13) {a b : Fin 15} {j : I}
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b)
    (starts : j∈contacts G R a) (ends : j+1∈contacts G R b) :
    ∃ W : Rim G 15, ∀ k,W.vertices k=labels G R (index j) a b k := by
  apply insert G R (index j) a b diff ao bo ab
  · exact (relation G).symmetric (touches.mp starts)
  rw [show cycleStep (index j) 1=index (j+1) from index_step j 1]
  exact touches.mp ends

theorem interior_label (G : Graph 15) (R : Rim G 13) (j : I) (a b : Fin 15)
    (k : Fin 15) (h : k.val<13) :
    labels G R (index j) a b k=R.vertices (index (j+1+(k.val:I))) := by
  unfold labels
  rw [ite_eq_left h,show cycleStep (index j) 1=index (j+1) from index_step j 1,
    index_step]

theorem same_edge (G : Graph 15) (R : Rim G 13) (avoid : ¬G.ContainsCycle 14)
    {a b : Fin 15} (W : Rim G 15) (i j : I)
    (hw : ∀ k,W.vertices k=labels G R (index j) a b k) (gap : i+1≠j) :
    rimDeg G R (i+1)+rimDeg G R (i+2)≤15 := by
  let r : I := i+1-(j+1)
  let k : Nat := r.val
  have rk : (k:I)=r := ZMod.natCast_zmod_val r
  have room : k<12 := by
    have l := ZMod.val_lt r
    by_contra! h
    have eq : k=12 := by change k<13 at l;omega
    have h1 : r=-1 := by rw [←rk,eq];decide
    apply gap
    have h2 := (sub_eq_iff_eq_add.mp h1)
    change i+1 = -1+(j+1) at h2
    rwa [add_comm j 1,←add_assoc,neg_add_cancel,zero_add] at h2
  let s : Fin 15 := ⟨k+1,by omega⟩
  let p : Fin 15 := ⟨k,by omega⟩
  have sp : cycleStep s 14=p := by
    apply Fin.ext
    change (k+1+14)%15=k
    omega
  have ar : j+1+(k:I)=i+1 := by
    rw [rk,add_comm,sub_add_cancel]
  have br : j+1+(s.val:I)=i+2 := by
    change j+1+((k+1:Nat):I)=i+2
    rw [Nat.cast_add,Nat.cast_one,←add_assoc,ar,add_assoc,show (1:I)+1=2 by decide]
  have hp : W.vertices p = R.vertices (index (i+1)) := by
    rw [hw,interior_label _ _ _ _ _ _ (by change k<13;omega)]
    change R.vertices (index (j+1+(k:I)))=_
    rw [ar]
  have hs : W.vertices s = R.vertices (index (i+2)) := by
    rw [hw,interior_label _ _ _ _ _ _ (by change k+1<13;omega),br]
  obtain ⟨cap,_⟩ := rim_degree G W avoid s
  rw [sp,hp,hs] at cap
  exact cap

theorem general (G : Graph 15) (P : C13HamiltonianPredecessors.Two G)
    (avoid : ¬G.ContainsCycle 14) (i : I) :
    rimDeg G P.retained (i+1)+rimDeg G P.retained (i+2)≤15 := by
  classical
  let A := contacts G P.retained P.first
  let B := contacts G P.retained P.second
  have ha : Disjoint A (shift A 1) := separated G P.retained P.first P.freshFirst avoid
  have hb : Disjoint B (shift B 1) := separated G P.retained P.second P.freshSecond avoid
  have ab : Disjoint (shift A 2) B :=
    cross G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge avoid
  have n := intersection_lower ha ab
  have wa := (weight_eq G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge)
  change TeamC14Swap.pairWeight G P.first P.second=A.card+B.card+2 at wa
  have p := P.lower
  change 15-3≤TeamC14Swap.pairWeight G P.first P.second at p
  have ca := card_independent ha
  have cb := card_independent hb
  have rev : Disjoint (shift B 2) A :=
    cross G P.retained P.second P.first P.different.symm P.freshSecond P.freshFirst
      ((relation G).symmetric P.edge) avoid
  have r := intersection_lower hb rev
  let J := shift A 1∩B
  let K := shift B 1∩A
  change 2*A.card+B.card≤13+J.card at n
  change 2*B.card+A.card≤13+K.card at r
  have disj : Disjoint J K := by
    rw [disjoint_left]
    exact fun _ hj hk=>disjoint_left.mp ha (mem_inter.mp hk).2 (mem_inter.mp hj).1
  have spare : ∃ m∈J∪K, m≠i+2 := by
    by_contra! all
    have sub : J∪K⊆{i+2} := fun m hm=>mem_singleton.mpr (all m hm)
    have upper := card_le_card sub
    rw [card_singleton,card_union_of_disjoint disj] at upper
    omega
  obtain ⟨m,two,distinct⟩ := spare
  have gap : i+1≠m-1 := by
    intro equ
    have h : m=(i+1)+1 := sub_eq_iff_eq_add.mp equ.symm
    rw [add_assoc,show (1:I)+1=2 by decide] at h
    exact distinct h
  rcases mem_union.mp two with one|other
  · have both := mem_inter.mp one
    obtain ⟨W,hw⟩ := with_slot G P.retained P.different P.freshFirst P.freshSecond
      P.edge (shifted.mp both.1) (by simpa using both.2)
    exact same_edge G P.retained avoid W i (m-1) hw gap
  have both := mem_inter.mp other
  obtain ⟨W,hw⟩ := with_slot G P.retained P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) (shifted.mp both.1) (by simpa using both.2)
  exact same_edge G P.retained avoid W i (m-1) hw gap

#print axioms general

end Erdos556External.TeamC14InsertBounds



/-! Private Erdős #556 collaboration under Christian Hissibini.
Close the odd Hamiltonian boundary from the order-15 contact profiles. -/
namespace Erdos556External.TeamC14Base

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open TeamC14PairCount TeamC14Contacts TeamC14Insert TeamC14InsertBounds
open Finset
open scoped BigOperators
set_option autoImplicit false

private theorem exceptional_slots :
    (0:I)∈maximumIndependent ∧ (1:I)∈oppositeMax ∧
    (9:I)∈oppositeMax ∧ (10:I)∈maximumIndependent ∧
    (11:I)∉maximumIndependent ∧ (12:I)∉maximumIndependent ∧
    (12:I)∉oppositeMax := by decide

private theorem translate_add (i j d : I) : (i-d)+j=(i+j)-d := by
  rw [sub_eq_add_neg,sub_eq_add_neg,add_right_comm]

private theorem placed (G : Graph 15) (R : Rim G 13) (d u : I) (a b : Fin 15)
    {W : Rim G 15} (hw : ∀ k,W.vertices k=labels G R (index (u-d)) a b k)
    (k : Fin 15) (h : k.val<13) :
    W.vertices k=R.vertices (index ((u+1+(k.val:I))-d)) := by
  rw [hw,interior_label G R (u-d) a b k h,translate_add,translate_add]

private theorem gaps (G : Graph 15) (P : C13HamiltonianPredecessors.Two G)
    (avoid : ¬G.ContainsCycle 14) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (i : I) (member : i∈nearGap) :
    rimDeg G P.retained ((i+1)-d)+rimDeg G P.retained ((i+2)-d) ≤14 := by
  let R := P.retained
  let a := P.first
  let b := P.second
  have translateA (x : I) : x∈maximumIndependent ↔ x-d∈contacts G R a := by
    rw [←aShape,shifted]
  have translateB (x : I) : x∈oppositeMax ↔ x-d∈contacts G R b := by
    rw [←bShape,shifted]
  have before : (0:I)-d∈contacts G R a := (translateA _).mp exceptional_slots.1
  have after : ((0:I)-d)+1∈contacts G R b := by
    rw [translate_add,zero_add]
    exact (translateB _).mp exceptional_slots.2.1
  obtain ⟨U,hu⟩ := with_slot G R P.different P.freshFirst P.freshSecond P.edge before after
  have before' : (9:I)-d∈contacts G R b := (translateB _).mp exceptional_slots.2.2.1
  have after' : ((9:I)-d)+1∈contacts G R a := by
    rw [translate_add,show (9:I)+1=10 by decide]
    exact (translateA _).mp exceptional_slots.2.2.2.1
  obtain ⟨V,hv⟩ := with_slot G R P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) before' after'
  have uAt34 := placed G R d 0 a b hu (9:Fin 15) (by decide)
  have uAt35 := placed G R d 0 a b hu (10:Fin 15) (by decide)
  have uAt36 := placed G R d 0 a b hu (11:Fin 15) (by decide)
  have vAt36 := placed G R d 9 b a hv (2:Fin 15) (by decide)
  have vAtZero := placed G R d 9 b a hv (3:Fin 15) (by decide)
  change U.vertices 9=R.vertices (index ((10:I)-d)) at uAt34
  change U.vertices 10=R.vertices (index ((11:I)-d)) at uAt35
  change U.vertices 11=R.vertices (index ((12:I)-d)) at uAt36
  change V.vertices 2=R.vertices (index ((12:I)-d)) at vAt36
  change V.vertices 3=R.vertices (index ((0:I)-d)) at vAtZero
  have uFirst : U.vertices 13=a := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(13:Fin 15).val<13) |>.trans (ite_eq_left rfl)
  have uSecond : U.vertices 14=b := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(14:Fin 15).val<13) |>.trans (ite_eq_right (by decide))
  have vSecond : V.vertices 14=a := by
    rw [hv]
    exact ite_eq_right (by decide : ¬(14:Fin 15).val<13) |>.trans (ite_eq_right (by decide))
  have absentA35 : ¬(relation G).Adj (R.vertices (index ((11:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.1 ((translateA 11).mpr (touches.mpr ((relation G).symmetric e)))
  have absentA36 : ¬(relation G).Adj (R.vertices (index ((12:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.2.1 ((translateA 12).mpr (touches.mpr ((relation G).symmetric e)))
  have absentB36 : ¬(relation G).Adj (R.vertices (index ((12:I)-d))) b :=
    fun e=>exceptional_slots.2.2.2.2.2.2 ((translateB 12).mpr (touches.mpr ((relation G).symmetric e)))
  simp only [nearGap,mem_insert,mem_singleton] at member
  rcases member with rfl|rfl|rfl
  · have p := (rim_degree G U avoid 10).2
    change (15≤deg G (U.vertices 9)+deg G (U.vertices 10) → _ ∧
      (relation G).Adj (U.vertices 10) (U.vertices 13)) at p
    rw [uAt34,uAt35,uFirst] at p
    change deg G (R.vertices (index ((10:I)-d)))+deg G (R.vertices (index ((11:I)-d)))≤14
    by_contra! h
    exact absentA35 (p h).2
  · have p := (rim_degree G U avoid 11).2
    change (15≤deg G (U.vertices 10)+deg G (U.vertices 11) → _ ∧
      (relation G).Adj (U.vertices 11) (U.vertices 14)) at p
    rw [uAt35,uAt36,uSecond] at p
    change deg G (R.vertices (index ((11:I)-d)))+deg G (R.vertices (index ((12:I)-d)))≤14
    by_contra! h
    exact absentB36 (p h).2
  have p := (rim_degree G V avoid 3).2
  change (15≤deg G (V.vertices 2)+deg G (V.vertices 3) →
    (relation G).Adj (V.vertices 2) (V.vertices 14) ∧ _) at p
  rw [vAt36,vAtZero,vSecond] at p
  change deg G (R.vertices (index ((12:I)-d)))+deg G (R.vertices (index ((0:I)-d)))≤14
  by_contra! h
  exact absentA36 (p h).1

private theorem high (G : Graph 15) (P : C13HamiltonianPredecessors.Two G)
    (best : TeamC14Swap.Maximal G P) (avoid : ¬G.ContainsCycle 14) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (weight : TeamC14Swap.pairWeight G P.first P.second=13) :
    4*G.edgeCount≤202 := by
  let R := P.retained
  let A := contacts G R P.first
  let B := contacts G R P.second
  let D (i : I) := rimDeg G R (i-d)
  have cap (i : I) : D (i+1)+D (i+2)≤15 := by
    dsimp only [D]
    rw [←translate_add,←translate_add]
    exact general G P avoid (i-d)
  have pay (i : I) (hi : i∈exchangeable maximumIndependent oppositeMax) :
      D (i+1)+D (i+2)≤13 := by
    have h : i-d∈exchangeable A B := by
      rw [←aShape,←bShape,exchangeable,mem_union,mem_inter,mem_inter,
        shifted,shifted,shifted,shifted] at hi
      simpa only [exchangeable,mem_union,mem_inter,shifted,sub_sub,
        add_comm d (-3)] using hi
    dsimp only [D]
    rw [←translate_add,←translate_add]
    simpa only [weight] using cheap G P best (i-d) h
  have capD := high_sum_cap (deg:=D) cap pay (gaps G P avoid d aShape bShape)
  have trans : (∑ i, D i) = ∑ i, rimDeg G R i := by
    have eq : (∑ i, rimDeg G R (i+(-d))) = ∑ i, rimDeg G R i :=
      Equiv.sum_comp (Equiv.addRight (-d)) (rimDeg G R)
    simpa only [D,sub_eq_add_neg] using eq
  rw [trans] at capD
  have edges := edge_sum G R P.first P.second P.different P.freshFirst P.freshSecond
  rw [weight] at edges
  omega

private def reverse {G : Graph 15} (P : C13HamiltonianPredecessors.Two G) :
    C13HamiltonianPredecessors.Two G :=
  ⟨P.retained,P.second,P.first,P.different.symm,(relation G).symmetric P.edge,
    P.freshSecond,P.freshFirst,by rw [Nat.add_comm];exact P.lower⟩

private theorem reversed_best {G : Graph 15} {P : C13HamiltonianPredecessors.Two G}
    (best : TeamC14Swap.Maximal G P) : TeamC14Swap.Maximal G (reverse P) := by
  intro Q
  have base := best Q
  unfold TeamC14Swap.pairWeight at base ⊢
  dsimp only [reverse]
  rw [Nat.add_comm ((relation G).degreeIn (List.finRange 15) P.second)]
  exact base

theorem base : TeamC14Hamiltonian.Base15 := by
  intro G _ dense hamiltonian
  by_contra avoid
  obtain ⟨P,best⟩ := TeamC14Swap.recruit_maximal G hamiltonian avoid dense
  let A := contacts G P.retained P.first
  let B := contacts G P.retained P.second
  have ha : Disjoint A (shift A 1) := separated G P.retained P.first P.freshFirst avoid
  have hb : Disjoint B (shift B 1) := separated G P.retained P.second P.freshSecond avoid
  have ab : Disjoint (shift A 2) B :=
    cross G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge avoid
  have ba : Disjoint (shift B 2) A :=
    cross G P.retained P.second P.first P.different.symm P.freshSecond P.freshFirst
      ((relation G).symmetric P.edge) avoid
  have abs : Disjoint (shift A (-2)) B := by
    have p := (translate_disjoint (d:=(-2:I)) ba).symm
    rw [shift_add,show (-2:I)+2=0 by decide,shift_zero] at p
    exact p
  have bound := upper_pair ha hb ab abs
  have credit : TeamC14Swap.pairWeight G P.first P.second=A.card+B.card+2 :=
    weight_eq G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge
  have w := P.lower
  change 15-3≤TeamC14Swap.pairWeight G P.first P.second at w
  by_cases small : A.card+B.card=10
  · have weight : TeamC14Swap.pairWeight G P.first P.second=12 := by omega
    have low := low_sum_cap (deg:=rimDeg G P.retained) ha hb ab ba small
      (general G P avoid) (fun i h=>by simpa only [weight] using cheap G P best i h)
    have edges := edge_sum G P.retained P.first P.second P.different P.freshFirst P.freshSecond
    rw [weight] at edges
    omega
  have weight : TeamC14Swap.pairWeight G P.first P.second=13 := by omega
  rcases normalize_high ha hb ab abs (by omega) with ⟨d,pa,pb⟩|⟨d,pb,pa⟩
  · have e := high G P best avoid d pa pb weight
    omega
  have wt : TeamC14Swap.pairWeight G (reverse P).first (reverse P).second=13 := by
    simpa only [TeamC14Swap.pairWeight,reverse,Nat.add_comm] using weight
  have e := high G (reverse P) (reversed_best best) avoid d pb pa wt
  omega

#print axioms base
end Erdos556External.TeamC14Base


/-! Exceptional starting bounds for the C14 exterior-block induction. -/
namespace Erdos556External.TeamC14Seeds

open RamseyC9 ExteriorBlockReduction TeamC14SeedPrelude
set_option autoImplicit false

theorem contains {n : Nat} (G : Graph n) (limit : n≤27)
    (dense : NearQuarter 0 G) (edgeMinimum : 13*(n-1)<2*G.edgeCount) :
    ContainsExact G 14 := by
  by_contra absent
  have long := long_cycle G edgeMinimum
  have over : G.HasCycleAtLeast 15 := by
    obtain ⟨c,bound,cycle,distinct,rim⟩ := long
    by_cases exactLength : c=14
    · subst c
      exact (absent ⟨cycle,distinct,rim⟩).elim
    exact ⟨c,by omega,cycle,distinct,rim⟩
  obtain ⟨s,labels,inj,sizeLow,sizeHigh,remaining,terminal⟩ :=
    exists_terminal_induced G (by decide) dense over
  apply absent
  apply exact_cycle_of_induced G labels inj
  by_cases split : BoolBipartite (G.induced labels)
  · apply TeamC14Bipartite.bipartite (G.induced labels) sizeLow remaining split
    rcases terminal with spanning | ⟨_,cycle⟩
    · obtain ⟨vertices,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,vertices,distinct,rim⟩
    · exact cycle
  · exact TeamC14Hamiltonian.hamiltonian TeamC14Base.base (G.induced labels)
      sizeLow (sizeHigh.trans limit) remaining split
      (terminal.resolve_right (fun alternative => split alternative.1))

theorem order26 (G : Graph 26) (absent : ¬ContainsExact G 14) : G.edgeCount≤162 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

theorem order27 (G : Graph 27) (absent : ¬ContainsExact G 14) : G.edgeCount≤170 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

#check order26
#check order27
#print axioms order26
#print axioms order27

end Erdos556External.TeamC14Seeds


/-! Circumference bound for the two exceptional orders of C12. -/
namespace Erdos556External.TeamC12SeedPrelude

open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

export TeamC36SeedPrelude (NearQuarter BoolBipartite exists_terminal_induced)

private theorem small_block {s : Nat} (B : Graph s) (small : s ≤ 11) :
    2 * B.edgeCount ≤ 11 * (s - 1) := by
  have sum := B.degree_sum (List.finRange s)
  rw [B.edgeCountIn_finRange] at sum
  have sumBound : ∀ names : List (Fin s),
      (names.map (B.degreeIn (List.finRange s))).sum ≤ names.length * (s - 1) := by
    intro names
    induction names with
    | nil => simp
    | cons v tail ih =>
      have member : v ∈ List.finRange s := by simp
      have deg := B.degreeIn_le_pred_length member
      rw [List.length_finRange] at deg
      simpa only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul, Nat.add_comm]
        using Nat.add_le_add ih deg
  have bounded := sumBound (List.finRange s)
  rw [List.length_finRange] at bounded
  exact (show 2 * B.edgeCount ≤ s * (s - 1) by omega).trans
    (Nat.mul_le_mul_right (s - 1) small)

theorem connected_block_bound {s : Nat} (B : Graph s) (connected : B.IsTwoConnected)
    (avoidLong : ¬ B.HasCycleAtLeast 12) : 2 * B.edgeCount ≤ 11 * (s - 1) := by
  by_cases small : s ≤ 11
  · exact small_block B small
  · have large : 12 ≤ s := by omega
    have cap := KopylovEven.kopylov_even (m := 6) B (by decide) large connected avoidLong
    have first : Nat.choose 7 2 = 21 := by decide
    have second : Nat.choose 10 2 = 45 := by decide
    rw [first, second, show s - 6 - 1 = s - 7 by omega,
      show s - 2 * 6 + 2 = s - 10 by omega] at cap
    change B.edgeCount ≤ max (21 + 5 * (s - 7)) (45 + 2 * (s - 10)) at cap
    by_cases ordering : 21 + 5 * (s - 7) ≤ 45 + 2 * (s - 10)
    · rw [max_eq_right ordering] at cap
      omega
    · rw [max_eq_left (by omega)] at cap
      omega

theorem long_cycle {n : Nat} (G : Graph n)
    (dense : 11 * (n - 1) < 2 * G.edgeCount) : G.HasCycleAtLeast 12 := by
  by_contra absent
  exact (Nat.not_lt_of_ge (TeamC36SeedPrelude.circumference_bound G (by decide) absent
    (fun _ B => connected_block_bound B))) dense

#print axioms long_cycle
end Erdos556External.TeamC12SeedPrelude





/-! Private Erdős #556 collaboration under Christian Hissibini. Find an
actual 6×6 cut with at most 4 missing edges and close the path of
length 11 on a retained edge. No approximation to the bipartition or
the induced graph enters the proof. -/
namespace Erdos556External.TeamC12Bipartite

open RamseyC9 ExteriorBlockReduction C13BipartiteDefects
open scoped BigOperators
set_option autoImplicit false

private theorem rooted_subset {n k : Nat} (S : Finset (Fin n)) (x : Fin n) (xIn : x∈S)
    (enough : k+1≤S.card) :
    ∃ A : Fin (k+1) ↪ Fin n,A 0=x ∧ (∀ i,A i∈S) := by
  classical
  have count : (S.erase x).card+1=S.card := Finset.card_erase_add_one xIn
  obtain ⟨tail,sub,size⟩ := Finset.exists_subset_card_eq (s:=S.erase x) (n:=k) (by omega)
  have exactly : Fintype.card (↥(tail : Set (Fin n)))=k := (Fintype.card_coe tail).trans size
  let e : Fin k ≃ ↥(tail : Set (Fin n)) :=
    (finCongr exactly.symm).trans (Fintype.equivFin _).symm
  let label : Fin (k+1)→Fin n := Fin.cases x (fun j=>(e j).val)
  have survive (j : Fin k) : (e j).val∈S.erase x := sub (e j).property
  have inject : Function.Injective label := by
    intro u v eq
    induction u using Fin.cases <;> induction v using Fin.cases
    · rfl
    · rename_i j
      have h : x=(e j).val := eq
      exact ((Finset.mem_erase.mp (survive j)).1 h.symm).elim
    · rename_i j
      have h : (e j).val=x := eq
      exact ((Finset.mem_erase.mp (survive j)).1 h).elim
    rename_i i j
    exact congrArg Fin.succ (e.injective (Subtype.ext eq))
  refine ⟨⟨label,inject⟩,rfl,?_⟩
  intro i
  induction i using Fin.cases with
  | zero => exact xIn
  | succ j => exact Finset.mem_of_mem_erase (survive j)

private theorem side_capacity {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ x y,G.Adj x y → part x≠part y) (c : Bool)
    (long : G.HasCycleAtLeast 13) : 6≤(side part c).card := by
  classical
  obtain ⟨len,lower,cycle,injective,rim⟩ := long
  let e (i : Fin 6) : Fin len := ⟨2*i.val,by have := i.isLt;omega⟩
  let o (i : Fin 6) : Fin len := ⟨2*i.val+1,by have := i.isLt;omega⟩
  have pair (i : Fin 6) : G.Adj (cycle (e i)) (cycle (o i)) := by
    have shift : cycleStep (e i) 1=o i := by
      apply Fin.ext
      change (2*i.val+1)%len=2*i.val+1
      exact Nat.mod_eq_of_lt (by have := i.isLt;omega)
    simpa only [shift] using rim (e i)
  let chosen (i : Fin 6) := if part (cycle (e i))=c then e i else o i
  let pick (i : Fin 6) := cycle (chosen i)
  have place (i : Fin 6) : part (pick i)=c := by
    unfold pick chosen
    split
    · assumption
    · rename_i wrong
      have opposite := proper _ _ (pair i)
      cases atEven : part (cycle (e i)) <;>
        cases atOdd : part (cycle (o i)) <;> cases c <;> simp_all
  have oneToOne : Function.Injective pick := by
    intro i j same
    have hit := congrArg Fin.val (injective same)
    unfold chosen at hit
    split at hit <;> split at hit <;> apply Fin.ext <;>
      dsimp only [e,o] at hit <;> omega
  have subset : (Finset.univ.image pick : Finset (Fin n))⊆side part c := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (member part c _).mpr (place i)
  have count := Finset.card_le_card subset
  rwa [Finset.card_image_of_injective _ oneToOne,Finset.card_univ,Fintype.card_fin] at count

private noncomputable def boolean {n : Nat} (G : Graph n) : RamseyC12.Graph n := by
  classical
  refine ⟨fun x y=>decide (G.Adj x y),?_,?_⟩
  · intro x y
    by_cases edge : G.Adj x y
    · simp [edge,G.symmetric edge]
    · have reverse : ¬ G.Adj y x := fun h=>edge (G.symmetric h)
      simp [edge,reverse]
  · intro x
    simp [G.loopless x]

private theorem cycle_of_rectangle {n : Nat} (G : Graph n) (X Y : Finset (Fin n))
    (xCount : X.card=6) (yCount : Y.card=6) (separate : Disjoint X Y)
    (budget : (TeamC72Trim.missing (boolean G).adj X Y).card+2≤6) :
    ContainsExact G 12 := by
  classical
  let H := boolean G
  change (TeamC72Trim.missing H.adj X Y).card+2≤6 at budget
  have present : ∃ x∈X,∃ y∈Y,G.Adj x y := by
    by_contra! none
    have allMissing : TeamC72Trim.missing H.adj X Y = X ×ˢ Y := by
      ext p
      simp only [TeamC72Trim.missing, Finset.mem_filter]
      constructor
      · exact And.left
      · intro cross
        obtain ⟨left,right⟩ := Finset.mem_product.mp cross
        have absent := none p.1 left p.2 right
        exact ⟨cross,by change decide (G.Adj p.1 p.2)=false; exact decide_eq_false absent⟩
    change (TeamC72Trim.missing H.adj X Y).card+2≤6 at budget
    rw [allMissing,Finset.card_product,xCount,yCount] at budget
    omega
  obtain ⟨x,hx,y,hy,edge⟩ := present
  obtain ⟨A,firstA,inX⟩ :=
    rooted_subset
      (k:=5) X x hx (by omega)
  obtain ⟨B,firstB,inY⟩ :=
    rooted_subset
      (k:=5) Y y hy (by omega)
  have outside : Disjoint (Set.range A) (Set.range B) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨i,rfl⟩ ⟨j,same⟩
    exact Finset.disjoint_left.mp separate (inX i) (same ▸ inY j)
  let relabel : (Fin 6 × Fin 6) ↪ (Fin n × Fin n) :=
    ⟨fun xy=>(A xy.1,B xy.2),by
      intro p q hit
      exact Prod.ext (A.injective (congrArg Prod.fst hit)) (B.injective (congrArg Prod.snd hit))⟩
  have included : (C13BrandtPrescribedBipartite.absent H A B).map relabel ⊆
      TeamC72Trim.missing H.adj X Y := by
    intro p hp
    obtain ⟨⟨i,j⟩,missing,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨inX i,inY j⟩,(Finset.mem_filter.mp missing).2⟩
  have enough := Finset.card_le_card included
  rw [Finset.card_map] at enough
  obtain ⟨Q⟩ := C13BrandtPrescribedBipartite.from_zero H A B outside (by omega)
  have start : Q.vertex 0=x := Q.first.trans firstA
  have finish : Q.vertex (Fin.last 11)=y := Q.last.trans firstB
  let path : G.SimplePath 11 x y :=
    ⟨Q.vertex,Q.injective,start,finish,fun i=>of_decide_eq_true (Q.consecutive i)⟩
  exact ⟨path.vertex,path.injective,G.cycle_embedding_of_closed_path path (G.symmetric edge)⟩

theorem bipartite {n : Nat} (G : Graph n) (lower : 13≤n)
    (dense : TeamC12SeedPrelude.NearQuarter 0 G) (split : TeamC12SeedPrelude.BoolBipartite G)
    (long : G.HasCycleAtLeast 13) : ContainsExact G 12 := by
  classical
  obtain ⟨part,proper⟩ := split
  let A := side part false
  let B := side part true
  let H := boolean G
  have counts : (TeamC72Trim.missing H.adj A B).card =
      ∑ x∈A,(defects G part false x).card := by
    unfold TeamC72Trim.missing
    simp only [Finset.card_eq_sum_ones]
    rw [Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [←Finset.sum_filter]
    have row : B.filter (fun y=>H.adj x y=false) = defects G part false x := by
      ext y
      simp [B,H,boolean,defects_spec]
    rw [row]
  have ledger := oriented G part proper false
  change G.edgeCount+(∑ x∈A,(defects G part false x).card)=A.card*B.card at ledger
  rw [←counts] at ledger
  have size : A.card+B.card=n := size_sum part false
  have deficit := TeamC72Trim.deficit (n:=n) (e:=G.edgeCount)
    (by omega) size (by omega) (by simpa [TeamC12SeedPrelude.NearQuarter] using dense)
  have left : 6≤A.card := side_capacity G part proper false long
  have right : 6≤B.card := side_capacity G part proper true long
  obtain ⟨X,subX,Y,subY,xCount,yCount,window⟩ :=
    TeamC72Trim.trim H.adj A B 6 (by decide) left right (by omega)
  have disjoint : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro v hx hy
    exact Bool.false_ne_true (((member part false _).mp (subX hx)).symm.trans
      ((member part true _).mp (subY hy)))
  exact cycle_of_rectangle G X Y xCount yCount disjoint window

#print axioms bipartite

end Erdos556External.TeamC12Bipartite


/-! Private Erdős #556 collaboration under Christian Hissibini.
Reuse both HFS predecessor constructions and the dense bipartite
closure. Only the odd Hamiltonian boundary at order 13 is assumed. -/
namespace Erdos556External.TeamC12Hamiltonian

open RamseyC12 C12RostaFrame C12ShortCircumference
set_option autoImplicit false

macro "brandtDescentFactSmall12%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BrandtDescent name.getId))
macro "teamBipartiteFactSmall12%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `TeamSmallEvenSeeds name.getId))

def Base13 : Prop :=
  ∀ G : Graph 13, ¬ (relation G).Bipartite →
    12*12+4 < 4*G.edgeCount → G.ContainsCycle 13 → G.ContainsCycle 12

private theorem identity_rim {n m : Nat} (G : Graph n) (R : Rim G m) :
    (G.induced R.vertices R.vertices.injective).ContainsCycle m :=
  ⟨id,Function.injective_id,fun i j next=>R.follows i j next⟩

private theorem transport {n m : Nat} (G : Graph n) (E : Fin m↪Fin n)
    (cycle : (G.induced E E.injective).ContainsCycle 12) : G.ContainsCycle 12 := by
  obtain ⟨f,once,links⟩ := cycle
  exact ⟨E∘f,E.injective.comp once,links⟩

private theorem dense_spanning_bipartite {n : Nat} (G : Graph n)
    (large : 13≤n) (_limit : n≤23) (bip : (relation G).Bipartite)
    (dense : (n-1)*(n-1)+4<4*G.edgeCount) (full : G.ContainsCycle n) :
    G.ContainsCycle 12 := by
  have density : TeamC12SeedPrelude.NearQuarter 0 (relation G) := by
    unfold TeamC12SeedPrelude.NearQuarter
    simpa [edge_count G] using dense
  obtain ⟨cycle,distinct,rim⟩ := (C12RimSplice.exact_iff G).mpr full
  have internal : (relation G).HasCycleAtLeast 13 := ⟨n,large,cycle,distinct,rim⟩
  exact (C12RimSplice.exact_iff G).mp
    (TeamC12Bipartite.bipartite (relation G) large density bip internal)

theorem on_boolean (base : Base13) :
    ∀ {n : Nat} (G : Graph n), 13≤n → n≤23 →
    ¬ (relation G).Bipartite → (n-1)*(n-1)+4<4*G.edgeCount →
    G.ContainsCycle n → G.ContainsCycle 12 := by
  classical
  intro n G large limit odd dense hamiltonian
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n=13
    · subst n
      exact base G odd dense hamiltonian
    by_contra avoid
    by_cases found : G.ContainsCycle (n-1)
    · obtain ⟨f,once,links⟩ := found
      let R : Rim G (n-1) := ⟨⟨f,once⟩,links⟩
      let J := G.induced R.vertices R.vertices.injective
      obtain ⟨a,range⟩ := C13HamiltonianPredecessors.one G (by omega) R
      have outside : a∉Set.range R.vertices := fun h=>(range a).mp h rfl
      have degree := SmallEvenOneOutside.cap 10 G R (by omega : n=(n-1)+1)
        (by omega) a outside avoid
      have payment := (brandtDescentFactSmall12% Erdos556External.C13BrandtDescent.remove_edge_count)
        G a R.vertices range
      have remDense : (n-1-1)*(n-1-1)+4<4*J.edgeCount :=
        Order144Arithmetic.preserve_after_low_degree_deletion
          (n:=n-1) (by omega) dense degree payment
      have hJ := identity_rim G R
      by_cases bip : (relation J).Bipartite
      · exact avoid (transport G R.vertices
          (dense_spanning_bipartite J (by omega) (by omega) bip remDense hJ))
      exact avoid (transport G R.vertices
        (ih (n-1) (by omega) J (by omega) (by omega) bip remDense hJ))
    obtain ⟨P⟩ := SmallEvenPredecessors.two G (by omega) hamiltonian found dense
    by_cases n74 : n=14
    · have cycle := C12RimSplice.exactRim G P.retained
      exact avoid (show G.ContainsCycle 12 from (show n-2=12 by omega) ▸ cycle)
    let J := G.induced P.retained.vertices P.retained.vertices.injective
    have remDense := C13HamiltonianPairRemainder.density G (by omega) P found odd dense
    have hJ := identity_rim G P.retained
    by_cases bip : (relation J).Bipartite
    · exact avoid (transport G P.retained.vertices
        (dense_spanning_bipartite J (by omega) (by omega) bip remDense hJ))
    exact avoid (transport G P.retained.vertices
      (ih (n-2) (by omega) J (by omega) (by omega) bip remDense hJ))

theorem hamiltonian (base : Base13) {n : Nat} (G : RamseyC9.Graph n)
    (large : 13≤n) (limit : n≤23) (density : TeamC12SeedPrelude.NearQuarter 0 G)
    (nonbip : ¬TeamC12SeedPrelude.BoolBipartite G) (full : ExteriorBlockReduction.ContainsExact G n) :
    ExteriorBlockReduction.ContainsExact G 12 := by
  classical
  let H := (teamBipartiteFactSmall12% Erdos556External.TeamC12Bipartite.boolean) G
  have same : relation H=G := by
    dsimp only [H,C12ShortCircumference.relation]
    cases G
    congr 1
    funext x y
    apply propext
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  have fullH : H.ContainsCycle n := (C12RimSplice.exact_iff H).mp (same.symm ▸ full)
  have odd : ¬(relation H).Bipartite := by
    rw [same]
    exact nonbip
  have denseH : (n-1)*(n-1)+4<4*H.edgeCount := by
    rw [←edge_count H,same]
    simpa [TeamC12SeedPrelude.NearQuarter] using density
  exact same ▸ (C12RimSplice.exact_iff H).mpr
    (on_boolean base H large limit odd denseH fullH)

#print axioms on_boolean
#print axioms hamiltonian
end Erdos556External.TeamC12Hamiltonian


/-! Private Erdős #556 collaboration under Christian Hissibini.
The two exterior vertices replace two actual consecutive rim vertices. -/
namespace Erdos556External.TeamC12Swap

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add)
set_option autoImplicit false

theorem replace (G : Graph 13) (R : Rim G 11) (a b : Fin 13)
    (different : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) (i : Fin 11)
    (left : (relation G).Adj (R.vertices i) a)
    (right : (relation G).Adj b (R.vertices (cycleStep i 3))) :
    ∃ T : Rim G 11, (R.vertices (cycleStep i 1))∉Set.range T.vertices ∧
      (R.vertices (cycleStep i 2))∉Set.range T.vertices := by
  let j₁ := cycleStep i 1
  let j₂ := cycleStep i 2
  let j₃ := cycleStep i 3
  have ij₁ : i≠j₁ := by
    intro e
    have h := congrArg Fin.val e
    change i.val=(i.val+1)%11 at h
    have := i.isLt
    omega
  have ij₂ : i≠j₂ := by
    intro e
    have h := congrArg Fin.val e
    change i.val=(i.val+2)%11 at h
    have := i.isLt
    omega
  have j₁j₂ : j₁≠j₂ := by
    intro e
    have h := congrArg Fin.val e
    change (i.val+1)%11=(i.val+2)%11 at h
    have := i.isLt
    omega
  have j₃j₁ : j₃≠j₁ := by
    intro e
    have h := congrArg Fin.val e
    change (i.val+3)%11=(i.val+1)%11 at h
    have := i.isLt
    omega
  have j₃j₂ : j₃≠j₂ := by
    intro e
    have h := congrArg Fin.val e
    change (i.val+3)%11=(i.val+2)%11 at h
    have := i.isLt
    omega
  have s₁ : cycleStep j₁ 1=j₂ := cycleStep_add i 1 1
  have s₂ : cycleStep j₂ 1=j₃ := cycleStep_add i 2 1
  have step_inj (x y : Fin 11) (h : cycleStep x 1=cycleStep y 1) : x=y := by
    apply Fin.ext
    have eq := congrArg Fin.val h
    change (x.val+1)%11=(y.val+1)%11 at eq
    have := x.isLt
    have := y.isLt
    omega
  let f (j : Fin 11) := if j=j₁ then a else if j=j₂ then b else R.vertices j
  have old_ne_a (j : Fin 11) : R.vertices j≠a := fun e=>ao ⟨j,e⟩
  have old_ne_b (j : Fin 11) : R.vertices j≠b := fun e=>bo ⟨j,e⟩
  have inj : Function.Injective f := by
    intro x y same
    by_cases x1 : x=j₁ <;> by_cases x2 : x=j₂ <;>
      by_cases y1 : y=j₁ <;> by_cases y2 : y=j₂
    all_goals
      simp only [f,j₁j₂.symm,x1,x2,y1,y2,ite_true,ite_false] at same
      first
      | exact (j₁j₂ (x1.symm.trans x2)).elim
      | exact (j₁j₂ (y1.symm.trans y2)).elim
      | exact x1.trans y1.symm
      | exact x2.trans y2.symm
      | exact (different same).elim
      | exact (different same.symm).elim
      | exact (old_ne_a _ same).elim
      | exact (old_ne_a _ same.symm).elim
      | exact (old_ne_b _ same).elim
      | exact (old_ne_b _ same.symm).elim
      | exact R.vertices.injective same
  have next (j : Fin 11) : (relation G).Adj (f j) (f (cycleStep j 1)) := by
    by_cases ji : j=i
    · subst j
      simpa only [f,ij₁,ij₂,ite_false,show cycleStep i 1=j₁ from rfl,ite_true] using left
    by_cases j1 : j=j₁
    · subst j
      simpa only [f,s₁,j₁j₂.symm,ite_true,ite_false] using ab
    by_cases j2 : j=j₂
    · subst j
      simpa only [f,s₂,j₁j₂.symm,j₃j₁,j₃j₂,ite_true,ite_false] using right
    have n1 : cycleStep j 1≠j₁ := fun e=>ji (step_inj j i e)
    have n2 : cycleStep j 1≠j₂ := fun e=>j1 (step_inj j j₁ (e.trans s₁.symm))
    have adj : (relation G).Adj (R.vertices j) (R.vertices (cycleStep j 1)) :=
      R.follows j _ rfl
    simpa only [f,j1,j2,n1,n2,ite_false] using adj
  let T : Rim G 11 := ⟨⟨f,inj⟩,fun x y hy=>by
    have eq : y=cycleStep x 1 := Fin.ext hy
    subst y
    exact next x⟩
  refine ⟨T,?_,?_⟩
  · rintro ⟨j,h⟩
    change f j=R.vertices j₁ at h
    by_cases j1 : j=j₁ <;> by_cases j2 : j=j₂
    all_goals
      simp only [f,j₁j₂.symm,j1,j2,ite_true,ite_false] at h
      first
      | exact old_ne_a _ h.symm
      | exact old_ne_b _ h.symm
      | exact j1 (R.vertices.injective h)
  · rintro ⟨j,h⟩
    change f j=R.vertices j₂ at h
    by_cases j1 : j=j₁ <;> by_cases j2 : j=j₂
    all_goals
      simp only [f,j₁j₂.symm,j1,j2,ite_true,ite_false] at h
      first
      | exact old_ne_a _ h.symm
      | exact old_ne_b _ h.symm
      | exact j2 (R.vertices.injective h)

#print axioms replace

/-- Total degree of the two physical omissions of a 11-cycle. -/
noncomputable def pairWeight (G : Graph 13) (a b : Fin 13) : Nat :=
  (relation G).degreeIn (List.finRange 13) a + (relation G).degreeIn (List.finRange 13) b

def Maximal (G : Graph 13) (P : C13HamiltonianPredecessors.Two G) : Prop :=
  ∀ Q : C13HamiltonianPredecessors.Two G, pairWeight G Q.first Q.second ≤
    pairWeight G P.first P.second

theorem recruit_maximal (G : Graph 13) (hamiltonian : G.ContainsCycle 13)
    (absent : ¬G.ContainsCycle 12) (dense : 12*12+4<4*G.edgeCount) :
    ∃ P : C13HamiltonianPredecessors.Two G, Maximal G P := by
  classical
  obtain ⟨P⟩ := SmallEvenPredecessors.two G (by omega) hamiltonian absent dense
  let admissible (w : Nat) := ∃ P : C13HamiltonianPredecessors.Two G,
    pairWeight G P.first P.second=w
  have witness : admissible (pairWeight G P.first P.second) := ⟨P,rfl⟩
  have bound (a b : Fin 13) : pairWeight G a b≤26 := by
    have ca := List.countP_le_length (p:=fun v=>decide ((relation G).Adj a v))
      (l:=List.finRange 13)
    have cb := List.countP_le_length (p:=fun v=>decide ((relation G).Adj b v))
      (l:=List.finRange 13)
    rw [List.length_finRange] at ca cb
    change (relation G).degreeIn (List.finRange 13) a≤13 at ca
    change (relation G).degreeIn (List.finRange 13) b≤13 at cb
    unfold pairWeight
    omega
  obtain ⟨M,top⟩ := Nat.findGreatest_spec (P:=admissible) (bound P.first P.second) witness
  refine ⟨M,fun Q=>?_⟩
  rw [top]
  exact Nat.le_findGreatest (P:=admissible) (bound Q.first Q.second) ⟨Q,rfl⟩

theorem maximal_swap (G : Graph 13) (P : C13HamiltonianPredecessors.Two G)
    (maximal : Maximal G P) (i : Fin 11)
    (x y : Fin 13) (different : x≠y)
    (xOff : x∉Set.range P.retained.vertices) (yOff : y∉Set.range P.retained.vertices)
    (xy : (relation G).Adj x y)
    (left : (relation G).Adj (P.retained.vertices i) x)
    (right : (relation G).Adj y (P.retained.vertices (cycleStep i 3))) :
    pairWeight G (P.retained.vertices (cycleStep i 1)) (P.retained.vertices (cycleStep i 2))
      ≤ pairWeight G P.first P.second := by
  set u := P.retained.vertices (cycleStep i 1)
  set v := P.retained.vertices (cycleStep i 2)
  by_contra! h
  obtain ⟨T,uOff,vOff⟩ := replace G P.retained x y different xOff yOff xy i left right
  have uv : (relation G).Adj u v := P.retained.follows _ _ (congrArg Fin.val (cycleStep_add i 1 1).symm)
  have lower : 13-3 ≤ pairWeight G u v := by
    have p := P.lower
    change 13-3 ≤ pairWeight G P.first P.second at p
    omega
  exact (Nat.not_le_of_lt h) (maximal
    ⟨T,u,v,fun e=>(relation G).loopless u (e.symm ▸ uv),uv,uOff,vOff,lower⟩)

#print axioms recruit_maximal
#print axioms maximal_swap


end Erdos556External.TeamC12Swap


/-! Private Erdős #556 collaboration under Christian Hissibini.
Degree count on the retained (cyclic) 11 vertices of a predecessor pair. -/
namespace Erdos556External.TeamC12PairCount

open Finset
open scoped BigOperators

abbrev I := ZMod 11

def shift (S : Finset I) (k : I) : Finset I :=
  S.map (Equiv.addRight k).toEmbedding

theorem shifted {S : Finset I} {k x : I} : x ∈ shift S k ↔ x-k ∈ S := by
  simp only [shift,mem_map,Equiv.toEmbedding_apply]
  change (∃ y∈S, y+k=x) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨x-k, hx, sub_add_cancel _ _⟩

@[simp] theorem shift_card (S : Finset I) (k : I) : (shift S k).card = S.card :=
  card_map _

@[simp] theorem shift_zero (S : Finset I) : shift S 0 = S := by
  ext x
  simp [shifted]

theorem shift_add (S : Finset I) (j k : I) : shift (shift S j) k = shift S (j+k) := by
  ext x
  simp [shifted, sub_sub, add_comm]

theorem disjoint_shift {S T : Finset I} (h : Disjoint S T) (k : I) :
    Disjoint (shift S k) (shift T k) := by
  rw [disjoint_left] at ⊢ h
  exact fun _ x y => h (shifted.mp x) (shifted.mp y)

theorem card_bound (S : Finset I) : S.card ≤ 11 := by
  simpa [ZMod.card] using card_le_univ S

theorem card_independent {S : Finset I} (h : Disjoint S (shift S 1)) :
    S.card≤5 := by
  have b := card_bound (S ∪ shift S 1)
  rw [card_union_of_disjoint h, shift_card] at b
  omega

def exchangeable (A B : Finset I) : Finset I :=
  (A ∩ shift B (-3)) ∪ (B ∩ shift A (-3))

theorem exchange_bound {A B : Finset I}
    (ha : Disjoint A (shift A 1)) (hb : Disjoint B (shift B 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A) :
    5*(A.card+B.card) ≤ 33+2*(exchangeable A B).card := by
  apply CyclicExchange.exchange_bound
  · exact fun i hi hj=>disjoint_left.mp ha hj (shifted.mpr (by simpa using hi))
  · exact fun i hi hj=>disjoint_left.mp hb hj (shifted.mpr (by simpa using hi))
  · exact fun i hi hj=>disjoint_left.mp ab (shifted.mpr (by simpa using hi)) hj
  · exact fun i hi hj=>disjoint_left.mp ba (shifted.mpr (by simpa using hi)) hj
  · intro i
    simp only [exchangeable,mem_union,mem_inter,shifted,sub_neg_eq_add]

#print axioms exchange_bound

theorem low_sum_cap {A B : Finset I} {deg : I→Nat}
    (ha : Disjoint A (shift A 1)) (hb : Disjoint B (shift B 1))
    (ab : Disjoint (shift A 2) B) (ba : Disjoint (shift B 2) A)
    (mass : A.card+B.card=8)
    (general : ∀ i, deg (i+1)+deg (i+2)≤13)
    (cheap : ∀ i ∈ exchangeable A B, deg (i+1)+deg (i+2)≤10) :
    2*((∑ i, deg i)+10)≤150 := by
  classical
  let S := exchangeable A B
  have c : 4≤S.card := by
    have key := exchange_bound ha hb ab ba
    change 5*(A.card+B.card)≤33+2*S.card at key
    omega
  let f : I→Nat := fun i=>deg (i+1)+deg (i+2)
  have low : ∑ i ∈ S, f i ≤ S.card * 10 := by
    calc
      ∑ i ∈ S, f i ≤ ∑ _ ∈ S, 10 := sum_le_sum cheap
      _ = _ := sum_const_nat (fun _ _=>rfl)
  have high : ∑ i ∈ Sᶜ, f i ≤ (11-S.card)*13 := by
    calc
      ∑ i ∈ Sᶜ, f i ≤ ∑ _ ∈ Sᶜ, 13 := sum_le_sum (fun i _=>general i)
      _ = _ := by rw [sum_const_nat (fun _ _=>rfl),card_compl,ZMod.card]
  have part := sum_sdiff (f:=f) (subset_univ S)
  rw [show (Finset.univ \ S) = Sᶜ from rfl] at part
  have shift1 := Equiv.sum_comp (Equiv.addRight (1:I)) deg
  have shift2 := Equiv.sum_comp (Equiv.addRight (2:I)) deg
  have total : ∑ i, f i = 2*∑ i, deg i := by
    dsimp only [f]
    rw [sum_add_distrib]
    change (∑ i, deg (i+1)) + (∑ i, deg (i+2)) = _
    change (∑ i, deg (i+1)) = _ at shift1
    change (∑ i, deg (i+2)) = _ at shift2
    rw [shift1,shift2]
    omega
  rw [total] at part
  have := card_bound S
  omega

#print axioms low_sum_cap

end Erdos556External.TeamC12PairCount


/-! Private Erdős #556 collaboration under Christian Hissibini.
The extremal contact pattern on 11 vertices and its exact finite sums. -/
namespace Erdos556External.TeamC12PairCount

open Finset
open scoped BigOperators

def maximumIndependent : Finset I :=
  univ.filter fun i=>i.val<10 ∧ i.val%2=0

def oppositeMax : Finset I :=
  (shift maximumIndependent 2 ∪ shift maximumIndependent (-2))ᶜ

theorem cardinalities :
    maximumIndependent.card=5 ∧ oppositeMax.card=4 ∧
    (exchangeable maximumIndependent oppositeMax).card=6 := by
  decide

theorem classify (A : Finset I) (ha : Disjoint A (shift A 1)) (max : A.card=5) :
    ∃ d : I, shift A d = maximumIndependent := by
  have na : (A ∪ shift A 1)ᶜ.card = 1 := by
    rw [card_compl,ZMod.card,card_union_of_disjoint ha,shift_card,max]
  obtain ⟨p,hp⟩ := card_eq_one.mp na
  let d : I := 10-p
  let T := shift A d
  have ht : Disjoint T (shift T 1) := by
    dsimp only [T]
    rw [shift_add, add_comm d 1, ←shift_add]
    exact disjoint_shift ha d
  have hgap (x : I) : (x∉T ∧ x∉shift T 1) ↔ x=10 := by
    have h : x-d ∈ (A ∪ shift A 1)ᶜ ↔ x-d=p := by rw [hp,mem_singleton]
    rw [mem_compl,mem_union,not_or,shifted] at h
    rw [show x-d-1=x-1-d by rw [sub_sub,sub_sub,add_comm d 1]] at h
    change (x∉shift A d ∧ x∉shift (shift A d) 1) ↔ _
    rw [shifted,shifted,shifted,h]
    dsimp only [d]
    rw [sub_eq_iff_eq_add,add_sub_cancel]
  have band : ∀ (k : Nat), k<10 → ((k:I) ∈ T ↔ k%2=0) := by
    intro k
    induction k with
    | zero =>
      intro _
      have absent := ((hgap 10).mpr rfl).1
      have s0 : (0:I)∉shift T 1 := by
        rw [shifted,show (0:I)-1=10 by decide]
        exact absent
      have t0 : (0:I)∈T := by
        by_contra h
        have contra := (hgap 0).mp ⟨h,s0⟩
        exact (by decide : (0:I)≠10) contra
      simp [t0]
    | succ k ih =>
      intro hk
      have prev := ih (by omega)
      have noGap : (↑(k+1):I) ≠ 10 := by
        intro contra
        have val := congrArg ZMod.val contra
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k+1<11)] at val
        change k+1=10 at val
        omega
      have s : (↑(k+1):I) ∈ shift T 1 ↔ (k:I)∈T := by
        rw [shifted,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      have flip : (↑(k+1):I) ∈ T ↔ (k:I)∉T := by
        refine ⟨fun y x=>(disjoint_left.mp ht y) (s.mpr x),fun x=>?_⟩
        by_contra y
        exact noGap ((hgap _).mp ⟨y,fun w=>x (s.mp w)⟩)
      have parity : ¬ k%2=0 ↔ (k+1)%2=0 := by omega
      exact flip.trans ((not_congr prev).trans parity)
  refine ⟨d,?_⟩
  change T = _
  ext x
  simp only [maximumIndependent,mem_filter,mem_univ,true_and]
  have z := ZMod.val_lt x
  by_cases small : x.val<10
  · have out := band x.val small
    rw [ZMod.natCast_zmod_val] at out
    exact out.trans (and_iff_right small).symm
  have edge : x = 10 := by
    rw [←ZMod.natCast_zmod_val x]
    exact congrArg (fun k : Nat=>(k:I)) (by omega : x.val=10)
  simp [edge,((hgap 10).mpr rfl).1]
  decide

theorem translate_disjoint {A B : Finset I} {s d : I}
    (h : Disjoint (shift A s) B) : Disjoint (shift (shift A d) s) (shift B d) := by
  rw [shift_add, add_comm d s, ←shift_add]
  exact disjoint_shift h d

theorem upper_pair {A B : Finset I} (ha : Disjoint A (shift A 1))
    (hb : Disjoint B (shift B 1))
    (plus : Disjoint (shift A 2) B) (minus : Disjoint (shift A (-2)) B) :
    A.card+B.card≤9 := by
  by_contra h
  have a := card_independent ha
  have b := card_independent hb
  obtain ⟨d,hd⟩ := classify A ha (by omega)
  have p := translate_disjoint (d:=d) plus
  have q := translate_disjoint (d:=d) minus
  rw [hd] at p q
  have le : shift B d ⊆ oppositeMax := by
    intro x hx
    rw [oppositeMax,mem_compl,mem_union]
    exact fun y=>y.elim (fun h=>(disjoint_left.mp p h) hx)
      (fun h=>(disjoint_left.mp q h) hx)
  have cap := card_le_card le
  rw [shift_card,cardinalities.2.1] at cap
  omega

theorem normalize_high {A B : Finset I} (ha : Disjoint A (shift A 1))
    (hb : Disjoint B (shift B 1))
    (plus : Disjoint (shift A 2) B) (minus : Disjoint (shift A (-2)) B)
    (mass : A.card+B.card=9) :
    (∃ d : I, shift A d = maximumIndependent ∧ shift B d = oppositeMax) ∨
    (∃ d : I, shift B d = maximumIndependent ∧ shift A d = oppositeMax) := by
  have normalize : ∀ P Q : Finset I,
      Disjoint P (shift P 1) → P.card=5 → Q.card=4 →
      Disjoint (shift P 2) Q → Disjoint (shift P (-2)) Q →
      ∃ d : I, shift P d = maximumIndependent ∧ shift Q d = oppositeMax := by
    intro P Q hi cp cq plus minus
    obtain ⟨d,hd⟩ := classify P hi cp
    have p := translate_disjoint (d:=d) plus
    have q := translate_disjoint (d:=d) minus
    rw [hd] at p q
    have le : shift Q d ⊆ oppositeMax := by
      intro x hx
      rw [oppositeMax,mem_compl,mem_union]
      exact fun y=>y.elim (fun h=>(disjoint_left.mp p h) hx)
        (fun h=>(disjoint_left.mp q h) hx)
    refine ⟨d,hd,eq_of_subset_of_card_le le ?_⟩
    rw [shift_card,cardinalities.2.1,cq]
  have a := card_independent ha
  have b := card_independent hb
  by_cases a30 : A.card=5
  · exact Or.inl (normalize A B ha a30 (by omega) plus minus)
  right
  have p := (translate_disjoint (d:=(2:I)) minus).symm
  have q := (translate_disjoint (d:=(-2:I)) plus).symm
  rw [shift_add,show (2:I)+(-2)=0 by decide,shift_zero] at p
  rw [shift_add,show (-2:I)+2=0 by decide,shift_zero] at q
  exact normalize B A hb (by omega) (by omega) p q

def nearGap : Finset I := {7,8,9}

set_option maxRecDepth 2048 in
theorem computed_partition :
    Disjoint nearGap (exchangeable maximumIndependent oppositeMax) ∧ nearGap.card=3 := by
  decide

theorem high_sum_cap {deg : I→Nat}
    (general : ∀ i, deg (i+1)+deg (i+2)≤13)
    (cheap : ∀ i ∈ exchangeable maximumIndependent oppositeMax, deg (i+1)+deg (i+2)≤11)
    (improved : ∀ i ∈ nearGap, deg (i+1)+deg (i+2)≤12) :
    2*((∑ i, deg i)+11)≤150 := by
  classical
  let S := exchangeable maximumIndependent oppositeMax
  let T := nearGap
  let f : I→Nat := fun i=>deg (i+1)+deg (i+2)
  have low : ∑ i ∈ S, f i ≤ S.card * 11 := by
    calc
      ∑ i ∈ S, f i ≤ ∑ _ ∈ S, 11 := sum_le_sum cheap
      _ = _ := sum_const_nat (fun _ _=>rfl)
  have med : ∑ i ∈ T, f i ≤ T.card * 12 := by
    calc
      ∑ i ∈ T, f i ≤ ∑ _ ∈ T, 12 := sum_le_sum improved
      _ = _ := sum_const_nat (fun _ _=>rfl)
  have high : ∑ i ∈ (S∪T)ᶜ, f i ≤ (11-(S∪T).card)*13 := by
    calc
      ∑ i ∈ (S∪T)ᶜ, f i ≤ ∑ _ ∈ (S∪T)ᶜ, 13 := sum_le_sum (fun i _=>general i)
      _ = _ := by rw [sum_const_nat (fun _ _=>rfl),card_compl,ZMod.card]
  have disj : Disjoint S T := computed_partition.1.symm
  rw [card_union_of_disjoint disj] at high
  have p := sum_sdiff (f:=f) (subset_univ (S∪T))
  change (∑ i ∈ (S∪T)ᶜ, f i) + (∑ i ∈ S∪T, f i) = _ at p
  rw [sum_union disj] at p
  have shift1 := Equiv.sum_comp (Equiv.addRight (1:I)) deg
  have shift2 := Equiv.sum_comp (Equiv.addRight (2:I)) deg
  have total : ∑ i, f i = 2*∑ i, deg i := by
    dsimp only [f]
    rw [sum_add_distrib]
    change (∑ i, deg (i+1)) + (∑ i, deg (i+2)) = _
    change (∑ i, deg (i+1)) = _ at shift1
    change (∑ i, deg (i+2)) = _ at shift2
    rw [shift1,shift2]
    omega
  rw [total] at p
  have cs : S.card=6 := cardinalities.2.2
  have ct : T.card=3 := computed_partition.2
  rw [cs] at low
  rw [ct] at med
  rw [cs,ct] at high
  omega

#print axioms upper_pair
#print axioms normalize_high
#print axioms high_sum_cap

end Erdos556External.TeamC12PairCount


/-! Private Erdős #556 collaboration under Christian Hissibini.
A physical Hamiltonian rim by inserting the adjacent exterior pair. -/
namespace Erdos556External.TeamC12Insert

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add cycleRotation_injective)
open ExteriorBlockReduction (ContainsExact)
set_option autoImplicit false

def labels (G : Graph 13) (R : Rim G 11) (i : Fin 11) (a b : Fin 13)
    (j : Fin 13) : Fin 13 :=
  if j.val<11 then R.vertices (cycleStep (cycleStep i 1) j.val)
  else if j.val=11 then a else b

theorem insert (G : Graph 13) (R : Rim G 11) (i : Fin 11) (a b : Fin 13)
    (different : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b)
    (left : (relation G).Adj (R.vertices i) a)
    (right : (relation G).Adj b (R.vertices (cycleStep i 1))) :
    ∃ W : Rim G 13, ∀ j,W.vertices j=labels G R i a b j := by
  let f := labels G R i a b
  let pivot := cycleStep i 1
  have old_ne_a (j : Fin 11) : R.vertices j≠a := fun e=>ao ⟨j,e⟩
  have old_ne_b (j : Fin 11) : R.vertices j≠b := fun e=>bo ⟨j,e⟩
  have inj : Function.Injective f := by
    intro x y same
    have hx := x.isLt
    have hy := y.isLt
    by_cases x0 : x.val<11 <;> by_cases y0 : y.val<11
    · have eq : R.vertices (cycleStep pivot x.val)=R.vertices (cycleStep pivot y.val) := by
        simpa only [f,labels,x0,y0,ite_true] using same
      have eq' : (⟨x.val,x0⟩ : Fin 11)=⟨y.val,y0⟩ :=
        cycleRotation_injective pivot (R.vertices.injective eq)
      exact Fin.ext (congrArg (fun i : Fin 11=>i.val) eq')
    · by_cases y1 : y.val=11
      · have eq : R.vertices (cycleStep pivot x.val)=a := by
          simpa only [f,labels,x0,y0,y1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_a _ eq).elim
      · have eq : R.vertices (cycleStep pivot x.val)=b := by
          simpa only [f,labels,x0,y0,y1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_b _ eq).elim
    · by_cases x1 : x.val=11
      · have eq : a=R.vertices (cycleStep pivot y.val) := by
          simpa only [f,labels,x0,y0,x1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_a _ eq.symm).elim
      · have eq : b=R.vertices (cycleStep pivot y.val) := by
          simpa only [f,labels,x0,y0,x1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_b _ eq.symm).elim
    by_cases x1 : x.val=11 <;> by_cases y1 : y.val=11
    · exact Fin.ext (by omega)
    · exact (different (by simpa only [f,labels,x0,y0,x1,y1,ite_true,ite_false,Nat.lt_irrefl] using same)).elim
    · exact (different ((by simpa only [f,labels,x0,y0,x1,y1,ite_true,ite_false,Nat.lt_irrefl] using same) :
        b=a).symm).elim
    · exact Fin.ext (by omega)
  have next (j : Fin 13) : (relation G).Adj (f j) (f (cycleStep j 1)) := by
    let k := cycleStep j 1
    have jLt := j.isLt
    have kval : k.val=(j.val+1)%13 := rfl
    by_cases interior : j.val<10
    · have ks : k.val=j.val+1 := by rw [kval,Nat.mod_eq_of_lt (by omega)]
      have kl : k.val<11 := by omega
      have jl : j.val<11 := by omega
      have adj : (relation G).Adj (R.vertices (cycleStep pivot j.val))
          (R.vertices (cycleStep pivot (j.val+1))) := by
        rw [←cycleStep_add]
        exact R.follows _ _ rfl
      change (relation G).Adj (f j) (f k)
      have bound : j.val+1<11 := by omega
      simpa only [f,labels,jl,kl,ite_true,ks,bound] using adj
    by_cases at70 : j.val=10
    · have kl : k.val=11 := by rw [kval,at70]
      have fj : f j=R.vertices i := by
        have jl : j.val<11 := by omega
        dsimp only [f,labels]
        rw [ite_eq_left jl,at70,show cycleStep (cycleStep i 1) 10=cycleStep i 11 from cycleStep_add i 1 10]
        congr 1
        apply Fin.ext
        change (i.val+11)%11=i.val
        rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
      have fk : f k=a := by simp [f,labels,kl]
      change (relation G).Adj (f j) (f k)
      rwa [fj,fk]
    by_cases at71 : j.val=11
    · have kl : k.val=12 := by rw [kval,at71]
      change (relation G).Adj (f j) (f k)
      simpa [f,labels,at71,kl] using ab
    have at72 : j.val=12 := by omega
    have kl : k.val=0 := by rw [kval,at72]
    have zero : cycleStep (cycleStep i 1) 0=cycleStep i 1 := Fin.ext (by
      change (pivot.val+0)%11=pivot.val
      rw [Nat.add_zero,Nat.mod_eq_of_lt pivot.isLt])
    change (relation G).Adj (f j) (f k)
    simpa [f,labels,at72,kl,zero] using right
  exact ⟨⟨⟨f,inj⟩,fun j k step=>by
    have eq : k=cycleStep j 1 := Fin.ext step
    subst k
    exact next j⟩,fun _=>rfl⟩

macro "teamC64DegreeFactSmall12%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BrandtNine name.getId))

theorem rim_degree (G : Graph 13) (W : Rim G 13) (avoid : ¬G.ContainsCycle 12)
    (s : Fin 13) :
    let u := W.vertices (cycleStep s 12)
    let v := W.vertices s
    let weight := (relation G).degreeIn (List.finRange 13) u +
      (relation G).degreeIn (List.finRange 13) v
    weight≤13 ∧
      (13≤weight → (relation G).Adj u (W.vertices (cycleStep s 9)) ∧
        (relation G).Adj v (W.vertices (cycleStep s 3))) := by
  dsimp only
  let K := (relation G).induced W.vertices
  have rim (i : Fin 13) : K.Adj i (cycleStep i 1) := W.follows _ _ rfl
  have no : ¬ContainsExact K 12 := by
    rintro ⟨f,inj,path⟩
    exact avoid ((C12RimSplice.exact_iff G).mp ⟨W.vertices∘f,W.vertices.injective.comp inj,path⟩)
  have weight (i : Fin 13) : K.degreeIn (List.finRange 13) i=
      (relation G).degreeIn (List.finRange 13) (W.vertices i) :=
    (teamC64DegreeFactSmall12% RamseyC9.Graph.degreeIn_spanning_labels) (relation G)
      W.vertices W.vertices.injective i
  have result := (HFSAdjacentChords.adjacent_chords K (by omega) rim no s)
  dsimp only at result
  have zero : cycleStep s 0=s := Fin.ext (by
    change (s.val+0)%13=s.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt s.isLt])
  rw [zero,weight,weight] at result
  exact ⟨result.1,result.2.1⟩

#print axioms insert
#print axioms rim_degree

end Erdos556External.TeamC12Insert



/-! Private Erdős #556 collaboration under Christian Hissibini.
Transport the physical 11-rim and its degrees to the cyclic contact-count module. -/
namespace Erdos556External.TeamC12Contacts

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add)
open TeamC12PairCount
open Finset
open scoped BigOperators
set_option autoImplicit false

def index (j : I) : Fin 11 := ⟨j.val,ZMod.val_lt j⟩

def label (j : Fin 11) : I := (j.val:I)

theorem index_label (j : Fin 11) : index (label j)=j := by
  apply Fin.ext
  change (↑j.val:I).val=j.val
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt]

theorem label_index (j : I) : label (index j)=j := ZMod.natCast_zmod_val j

def coords : I ≃ Fin 11 := ⟨index,label,label_index,index_label⟩

theorem index_step (j : I) (k : Nat) : cycleStep (index j) k=index (j+k) := by
  apply Fin.ext
  change (j.val+k)%11=(j+(k:I)).val
  rw [ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]

noncomputable def contacts (G : Graph 13) (R : Rim G 11) (a : Fin 13) : Finset I := by
  classical
  exact univ.filter fun i=>(relation G).Adj a (R.vertices (index i))

theorem touches {G : Graph 13} {R : Rim G 11} {a : Fin 13} {i : I} :
    i ∈ contacts G R a ↔ (relation G).Adj a (R.vertices (index i)) := by
  classical
  simp [contacts]

macro "teamC64OutsideFactSmall12%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13HamiltonianOutsidePair name.getId))

theorem corresponding (G : Graph 13) (R : Rim G 11) (a : Fin 13) :
    contacts G R a =
      ((teamC64OutsideFactSmall12% Erdos556External.C13HamiltonianOutsidePair.touches) G R a).map
        coords.symm.toEmbedding := by
  classical
  ext j
  rw [touches,mem_map]
  constructor
  · intro h
    refine ⟨index j,?_,label_index j⟩
    exact (teamC64OutsideFactSmall12% Erdos556External.C13HamiltonianOutsidePair.contact).mpr h
  rintro ⟨i,h,e⟩
  change label i=j at e
  rw [←e,index_label]
  exact (teamC64OutsideFactSmall12% Erdos556External.C13HamiltonianOutsidePair.contact).mp h

theorem separated (G : Graph 13) (R : Rim G 11) (a : Fin 13)
    (off : a∉Set.range R.vertices) (avoid : ¬G.ContainsCycle 12) :
    Disjoint (contacts G R a) (shift (contacts G R a) 1) := by
  rw [disjoint_left]
  intro i atI prev
  have h := (teamC64OutsideFactSmall12% Erdos556External.C13HamiltonianOutsidePair.noNext)
    G R (by decide) a off avoid
  let j := i-1
  have atJ : j∈contacts G R a := shifted.mp prev
  have p : cycleStep (index j) 1=index i := by
    rw [index_step]
    change index ((i-1)+1)=index i
    rw [sub_add_cancel]
  have jContact := (teamC64OutsideFactSmall12% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp atJ)
  have iContact := (teamC64OutsideFactSmall12% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp atI)
  exact h _ jContact (p.symm ▸ iContact)

theorem cross (G : Graph 13) (R : Rim G 11) (a b : Fin 13)
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) (avoid : ¬G.ContainsCycle 12) :
    Disjoint (shift (contacts G R a) 2) (contacts G R b) := by
  rw [disjoint_left]
  intro i fromA fromB
  have h := (teamC64OutsideFactSmall12% Erdos556External.C13HamiltonianOutsidePair.noTwo)
    G R (by decide) a b diff ao bo ab avoid
  let j := i-2
  have atJ : j∈contacts G R a := shifted.mp fromA
  have p : cycleStep (index j) 2=index i := by
    rw [index_step]
    change index ((i-2)+2)=index i
    rw [sub_add_cancel]
  have jContact := (teamC64OutsideFactSmall12% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp atJ)
  have iContact := (teamC64OutsideFactSmall12% Erdos556External.C13HamiltonianOutsidePair.contact).mpr
    (touches.mp fromB)
  exact h _ jContact (p.symm ▸ iContact)

noncomputable def deg (G : Graph 13) (x : Fin 13) : Nat :=
  (relation G).degreeIn (List.finRange 13) x

noncomputable def rimDeg (G : Graph 13) (R : Rim G 11) (i : I) : Nat :=
  deg G (R.vertices (index i))

theorem weight_eq (G : Graph 13) (R : Rim G 11) (a b : Fin 13)
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) :
    TeamC12Swap.pairWeight G a b=(contacts G R a).card+(contacts G R b).card+2 := by
  classical
  let H := relation G
  have all := (teamC64OutsideFactSmall12% Erdos556External.C13HamiltonianOutsidePair.range_plus_two)
    G R (by decide) a b diff ao bo
  have payment (x : Fin 13) (p : H.degreeIn [a,b] x=1) :
    deg G x=(contacts G R x).card+1 := by
    have list := all.countP_eq (fun z=>decide (H.Adj x z))
    change deg G x=H.degreeIn ([a,b]++(List.finRange 11).map R.vertices) x at list
    rw [list,H.degreeIn_append,p]
    change 1+(relation G).degreeIn ((List.finRange 11).map R.vertices) x=_
    rw [(teamC64OutsideFactSmall12% Erdos556External.C13HamiltonianOutsidePair.degree) G R x,
      corresponding,card_map,Nat.add_comm]
  have pa := payment a (by simp [RamseyC9.Graph.degreeIn, H.loopless a, show H.Adj a b from ab])
  have pb := payment b (by simp [RamseyC9.Graph.degreeIn, H.loopless b,
    show H.Adj b a from H.symmetric ab])
  change deg G a+deg G b=_
  omega

theorem edge_sum (G : Graph 13) (R : Rim G 11) (a b : Fin 13)
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices) :
    2*G.edgeCount = (∑ i, rimDeg G R i) + TeamC12Swap.pairWeight G a b := by
  classical
  let H := relation G
  have all := (teamC64OutsideFactSmall12% Erdos556External.C13HamiltonianOutsidePair.range_plus_two)
    G R (by decide) a b diff ao bo
  have sum := (all.map (deg G)).sum_eq
  rw [List.map_append,List.sum_append,List.map_map] at sum
  have handshake := H.degree_sum (List.finRange 13)
  rw [H.edgeCountIn_finRange] at handshake
  change ((List.finRange 13).map (deg G)).sum=2*H.edgeCount at handshake
  rw [show H.edgeCount=G.edgeCount from edge_count G] at handshake
  have fin : ((List.finRange 11).map (deg G ∘ R.vertices)).sum =
      ∑ i : Fin 11, (deg G ∘ R.vertices) i := by
    rw [sum_list_map_count]
    have cover : (List.finRange 11).toFinset=univ := by ext i;simp
    have one (i : Fin 11) : List.count i (List.finRange 11)=1 :=
      List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange _)
    simp [cover,one]
  have zz := coords.sum_comp (deg G ∘ R.vertices)
  change (∑ i, rimDeg G R i)=_ at zz
  rw [handshake,fin,←zz] at sum
  change 2*G.edgeCount=deg G a+deg G b+0+(∑ i, rimDeg G R i) at sum
  change 2*G.edgeCount=(_ : Nat)+ (deg G a+deg G b)
  omega

theorem cheap (G : Graph 13) (P : C13HamiltonianPredecessors.Two G)
    (maximal : TeamC12Swap.Maximal G P) (i : I)
    (exchange : i∈exchangeable (contacts G P.retained P.first) (contacts G P.retained P.second)) :
    rimDeg G P.retained (i+1)+rimDeg G P.retained (i+2)≤
      TeamC12Swap.pairWeight G P.first P.second := by
  have eq1 : cycleStep (index i) 1=index (i+1) := index_step i 1
  have eq2 : cycleStep (index i) 2=index (i+2) := index_step i 2
  have eq3 : cycleStep (index i) 3=index (i+3) := index_step i 3
  have contact3 (x : Fin 13) : i∈shift (contacts G P.retained x) (-3) →
      (relation G).Adj x (P.retained.vertices (cycleStep (index i) 3)) := by
    intro h
    rw [eq3]
    apply touches.mp
    simpa only [sub_neg_eq_add] using shifted.mp h
  have go (x y : Fin 13) (d : x≠y) (xo : x∉Set.range P.retained.vertices)
      (yo : y∉Set.range P.retained.vertices) (xy : (relation G).Adj x y)
      (onx : i∈contacts G P.retained x) (ony : i∈shift (contacts G P.retained y) (-3)) :=
    TeamC12Swap.maximal_swap G P maximal (index i) x y d xo yo xy
      ((relation G).symmetric (touches.mp onx)) (contact3 y ony)
  rw [exchangeable,mem_union,mem_inter,mem_inter] at exchange
  rcases exchange with h|h
  · have o := go P.first P.second P.different P.freshFirst P.freshSecond P.edge h.1 h.2
    rw [eq1,eq2] at o
    exact o
  have o := go P.second P.first P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) h.1 h.2
  rw [eq1,eq2] at o
  exact o

#print axioms edge_sum
#print axioms weight_eq
#print axioms cheap

end Erdos556External.TeamC12Contacts



/-! Private Erdős #556 collaboration under Christian Hissibini.
The actual Hamiltonian insertions in the order-13 boundary argument. -/
namespace Erdos556External.TeamC12InsertBounds

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open TeamC12PairCount TeamC12Contacts TeamC12Insert
open Finset
set_option autoImplicit false

theorem intersection_lower {A B : Finset I}
    (ha : Disjoint A (shift A 1)) (ab : Disjoint (shift A 2) B) :
    2*A.card+B.card≤11+(shift A 1∩B).card := by
  have p := disjoint_shift ha 1
  rw [shift_add,show (1:I)+1=2 by decide] at p
  have cover : shift A 1∪B ⊆ (shift A 2)ᶜ := by
    intro j h
    rw [mem_union] at h
    rw [mem_compl]
    exact fun bad=>h.elim (fun good=>(disjoint_left.mp p good) bad)
      (fun good=>(disjoint_left.mp ab bad) good)
  have lower := card_le_card cover
  have mass := card_union_add_card_inter (shift A 1) B
  rw [card_compl,ZMod.card,shift_card] at lower
  rw [shift_card] at mass
  have := card_independent ha
  omega

theorem with_slot (G : Graph 13) (R : Rim G 11) {a b : Fin 13} {j : I}
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b)
    (starts : j∈contacts G R a) (ends : j+1∈contacts G R b) :
    ∃ W : Rim G 13, ∀ k,W.vertices k=labels G R (index j) a b k := by
  apply insert G R (index j) a b diff ao bo ab
  · exact (relation G).symmetric (touches.mp starts)
  rw [show cycleStep (index j) 1=index (j+1) from index_step j 1]
  exact touches.mp ends

theorem interior_label (G : Graph 13) (R : Rim G 11) (j : I) (a b : Fin 13)
    (k : Fin 13) (h : k.val<11) :
    labels G R (index j) a b k=R.vertices (index (j+1+(k.val:I))) := by
  unfold labels
  rw [ite_eq_left h,show cycleStep (index j) 1=index (j+1) from index_step j 1,
    index_step]

theorem same_edge (G : Graph 13) (R : Rim G 11) (avoid : ¬G.ContainsCycle 12)
    {a b : Fin 13} (W : Rim G 13) (i j : I)
    (hw : ∀ k,W.vertices k=labels G R (index j) a b k) (gap : i+1≠j) :
    rimDeg G R (i+1)+rimDeg G R (i+2)≤13 := by
  let r : I := i+1-(j+1)
  let k : Nat := r.val
  have rk : (k:I)=r := ZMod.natCast_zmod_val r
  have room : k<10 := by
    have l := ZMod.val_lt r
    by_contra! h
    have eq : k=10 := by change k<11 at l;omega
    have h1 : r=-1 := by rw [←rk,eq];decide
    apply gap
    have h2 := (sub_eq_iff_eq_add.mp h1)
    change i+1 = -1+(j+1) at h2
    rwa [add_comm j 1,←add_assoc,neg_add_cancel,zero_add] at h2
  let s : Fin 13 := ⟨k+1,by omega⟩
  let p : Fin 13 := ⟨k,by omega⟩
  have sp : cycleStep s 12=p := by
    apply Fin.ext
    change (k+1+12)%13=k
    omega
  have ar : j+1+(k:I)=i+1 := by
    rw [rk,add_comm,sub_add_cancel]
  have br : j+1+(s.val:I)=i+2 := by
    change j+1+((k+1:Nat):I)=i+2
    rw [Nat.cast_add,Nat.cast_one,←add_assoc,ar,add_assoc,show (1:I)+1=2 by decide]
  have hp : W.vertices p = R.vertices (index (i+1)) := by
    rw [hw,interior_label _ _ _ _ _ _ (by change k<11;omega)]
    change R.vertices (index (j+1+(k:I)))=_
    rw [ar]
  have hs : W.vertices s = R.vertices (index (i+2)) := by
    rw [hw,interior_label _ _ _ _ _ _ (by change k+1<11;omega),br]
  obtain ⟨cap,_⟩ := rim_degree G W avoid s
  rw [sp,hp,hs] at cap
  exact cap

theorem general (G : Graph 13) (P : C13HamiltonianPredecessors.Two G)
    (avoid : ¬G.ContainsCycle 12) (i : I) :
    rimDeg G P.retained (i+1)+rimDeg G P.retained (i+2)≤13 := by
  classical
  let A := contacts G P.retained P.first
  let B := contacts G P.retained P.second
  have ha : Disjoint A (shift A 1) := separated G P.retained P.first P.freshFirst avoid
  have hb : Disjoint B (shift B 1) := separated G P.retained P.second P.freshSecond avoid
  have ab : Disjoint (shift A 2) B :=
    cross G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge avoid
  have n := intersection_lower ha ab
  have wa := (weight_eq G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge)
  change TeamC12Swap.pairWeight G P.first P.second=A.card+B.card+2 at wa
  have p := P.lower
  change 13-3≤TeamC12Swap.pairWeight G P.first P.second at p
  have ca := card_independent ha
  have cb := card_independent hb
  have rev : Disjoint (shift B 2) A :=
    cross G P.retained P.second P.first P.different.symm P.freshSecond P.freshFirst
      ((relation G).symmetric P.edge) avoid
  have r := intersection_lower hb rev
  let J := shift A 1∩B
  let K := shift B 1∩A
  change 2*A.card+B.card≤11+J.card at n
  change 2*B.card+A.card≤11+K.card at r
  have disj : Disjoint J K := by
    rw [disjoint_left]
    exact fun _ hj hk=>disjoint_left.mp ha (mem_inter.mp hk).2 (mem_inter.mp hj).1
  have spare : ∃ m∈J∪K, m≠i+2 := by
    by_contra! all
    have sub : J∪K⊆{i+2} := fun m hm=>mem_singleton.mpr (all m hm)
    have upper := card_le_card sub
    rw [card_singleton,card_union_of_disjoint disj] at upper
    omega
  obtain ⟨m,two,distinct⟩ := spare
  have gap : i+1≠m-1 := by
    intro equ
    have h : m=(i+1)+1 := sub_eq_iff_eq_add.mp equ.symm
    rw [add_assoc,show (1:I)+1=2 by decide] at h
    exact distinct h
  rcases mem_union.mp two with one|other
  · have both := mem_inter.mp one
    obtain ⟨W,hw⟩ := with_slot G P.retained P.different P.freshFirst P.freshSecond
      P.edge (shifted.mp both.1) (by simpa using both.2)
    exact same_edge G P.retained avoid W i (m-1) hw gap
  have both := mem_inter.mp other
  obtain ⟨W,hw⟩ := with_slot G P.retained P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) (shifted.mp both.1) (by simpa using both.2)
  exact same_edge G P.retained avoid W i (m-1) hw gap

#print axioms general

end Erdos556External.TeamC12InsertBounds



/-! Private Erdős #556 collaboration under Christian Hissibini.
Close the odd Hamiltonian boundary from the order-13 contact profiles. -/
namespace Erdos556External.TeamC12Base

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open TeamC12PairCount TeamC12Contacts TeamC12Insert TeamC12InsertBounds
open Finset
open scoped BigOperators
set_option autoImplicit false

private theorem exceptional_slots :
    (0:I)∈maximumIndependent ∧ (1:I)∈oppositeMax ∧
    (7:I)∈oppositeMax ∧ (8:I)∈maximumIndependent ∧
    (9:I)∉maximumIndependent ∧ (10:I)∉maximumIndependent ∧
    (10:I)∉oppositeMax := by decide

private theorem translate_add (i j d : I) : (i-d)+j=(i+j)-d := by
  rw [sub_eq_add_neg,sub_eq_add_neg,add_right_comm]

private theorem placed (G : Graph 13) (R : Rim G 11) (d u : I) (a b : Fin 13)
    {W : Rim G 13} (hw : ∀ k,W.vertices k=labels G R (index (u-d)) a b k)
    (k : Fin 13) (h : k.val<11) :
    W.vertices k=R.vertices (index ((u+1+(k.val:I))-d)) := by
  rw [hw,interior_label G R (u-d) a b k h,translate_add,translate_add]

private theorem gaps (G : Graph 13) (P : C13HamiltonianPredecessors.Two G)
    (avoid : ¬G.ContainsCycle 12) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (i : I) (member : i∈nearGap) :
    rimDeg G P.retained ((i+1)-d)+rimDeg G P.retained ((i+2)-d) ≤12 := by
  let R := P.retained
  let a := P.first
  let b := P.second
  have translateA (x : I) : x∈maximumIndependent ↔ x-d∈contacts G R a := by
    rw [←aShape,shifted]
  have translateB (x : I) : x∈oppositeMax ↔ x-d∈contacts G R b := by
    rw [←bShape,shifted]
  have before : (0:I)-d∈contacts G R a := (translateA _).mp exceptional_slots.1
  have after : ((0:I)-d)+1∈contacts G R b := by
    rw [translate_add,zero_add]
    exact (translateB _).mp exceptional_slots.2.1
  obtain ⟨U,hu⟩ := with_slot G R P.different P.freshFirst P.freshSecond P.edge before after
  have before' : (7:I)-d∈contacts G R b := (translateB _).mp exceptional_slots.2.2.1
  have after' : ((7:I)-d)+1∈contacts G R a := by
    rw [translate_add,show (7:I)+1=8 by decide]
    exact (translateA _).mp exceptional_slots.2.2.2.1
  obtain ⟨V,hv⟩ := with_slot G R P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) before' after'
  have uAt34 := placed G R d 0 a b hu (7:Fin 13) (by decide)
  have uAt35 := placed G R d 0 a b hu (8:Fin 13) (by decide)
  have uAt36 := placed G R d 0 a b hu (9:Fin 13) (by decide)
  have vAt36 := placed G R d 7 b a hv (2:Fin 13) (by decide)
  have vAtZero := placed G R d 7 b a hv (3:Fin 13) (by decide)
  change U.vertices 7=R.vertices (index ((8:I)-d)) at uAt34
  change U.vertices 8=R.vertices (index ((9:I)-d)) at uAt35
  change U.vertices 9=R.vertices (index ((10:I)-d)) at uAt36
  change V.vertices 2=R.vertices (index ((10:I)-d)) at vAt36
  change V.vertices 3=R.vertices (index ((0:I)-d)) at vAtZero
  have uFirst : U.vertices 11=a := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(11:Fin 13).val<11) |>.trans (ite_eq_left rfl)
  have uSecond : U.vertices 12=b := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(12:Fin 13).val<11) |>.trans (ite_eq_right (by decide))
  have vSecond : V.vertices 12=a := by
    rw [hv]
    exact ite_eq_right (by decide : ¬(12:Fin 13).val<11) |>.trans (ite_eq_right (by decide))
  have absentA35 : ¬(relation G).Adj (R.vertices (index ((9:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.1 ((translateA 9).mpr (touches.mpr ((relation G).symmetric e)))
  have absentA36 : ¬(relation G).Adj (R.vertices (index ((10:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.2.1 ((translateA 10).mpr (touches.mpr ((relation G).symmetric e)))
  have absentB36 : ¬(relation G).Adj (R.vertices (index ((10:I)-d))) b :=
    fun e=>exceptional_slots.2.2.2.2.2.2 ((translateB 10).mpr (touches.mpr ((relation G).symmetric e)))
  simp only [nearGap,mem_insert,mem_singleton] at member
  rcases member with rfl|rfl|rfl
  · have p := (rim_degree G U avoid 8).2
    change (13≤deg G (U.vertices 7)+deg G (U.vertices 8) → _ ∧
      (relation G).Adj (U.vertices 8) (U.vertices 11)) at p
    rw [uAt34,uAt35,uFirst] at p
    change deg G (R.vertices (index ((8:I)-d)))+deg G (R.vertices (index ((9:I)-d)))≤12
    by_contra! h
    exact absentA35 (p h).2
  · have p := (rim_degree G U avoid 9).2
    change (13≤deg G (U.vertices 8)+deg G (U.vertices 9) → _ ∧
      (relation G).Adj (U.vertices 9) (U.vertices 12)) at p
    rw [uAt35,uAt36,uSecond] at p
    change deg G (R.vertices (index ((9:I)-d)))+deg G (R.vertices (index ((10:I)-d)))≤12
    by_contra! h
    exact absentB36 (p h).2
  have p := (rim_degree G V avoid 3).2
  change (13≤deg G (V.vertices 2)+deg G (V.vertices 3) →
    (relation G).Adj (V.vertices 2) (V.vertices 12) ∧ _) at p
  rw [vAt36,vAtZero,vSecond] at p
  change deg G (R.vertices (index ((10:I)-d)))+deg G (R.vertices (index ((0:I)-d)))≤12
  by_contra! h
  exact absentA36 (p h).1

private theorem high (G : Graph 13) (P : C13HamiltonianPredecessors.Two G)
    (best : TeamC12Swap.Maximal G P) (avoid : ¬G.ContainsCycle 12) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (weight : TeamC12Swap.pairWeight G P.first P.second=11) :
    4*G.edgeCount≤150 := by
  let R := P.retained
  let A := contacts G R P.first
  let B := contacts G R P.second
  let D (i : I) := rimDeg G R (i-d)
  have cap (i : I) : D (i+1)+D (i+2)≤13 := by
    dsimp only [D]
    rw [←translate_add,←translate_add]
    exact general G P avoid (i-d)
  have pay (i : I) (hi : i∈exchangeable maximumIndependent oppositeMax) :
      D (i+1)+D (i+2)≤11 := by
    have h : i-d∈exchangeable A B := by
      rw [←aShape,←bShape,exchangeable,mem_union,mem_inter,mem_inter,
        shifted,shifted,shifted,shifted] at hi
      simpa only [exchangeable,mem_union,mem_inter,shifted,sub_sub,
        add_comm d (-3)] using hi
    dsimp only [D]
    rw [←translate_add,←translate_add]
    simpa only [weight] using cheap G P best (i-d) h
  have capD := high_sum_cap (deg:=D) cap pay (gaps G P avoid d aShape bShape)
  have trans : (∑ i, D i) = ∑ i, rimDeg G R i := by
    have eq : (∑ i, rimDeg G R (i+(-d))) = ∑ i, rimDeg G R i :=
      Equiv.sum_comp (Equiv.addRight (-d)) (rimDeg G R)
    simpa only [D,sub_eq_add_neg] using eq
  rw [trans] at capD
  have edges := edge_sum G R P.first P.second P.different P.freshFirst P.freshSecond
  rw [weight] at edges
  omega

private def reverse {G : Graph 13} (P : C13HamiltonianPredecessors.Two G) :
    C13HamiltonianPredecessors.Two G :=
  ⟨P.retained,P.second,P.first,P.different.symm,(relation G).symmetric P.edge,
    P.freshSecond,P.freshFirst,by rw [Nat.add_comm];exact P.lower⟩

private theorem reversed_best {G : Graph 13} {P : C13HamiltonianPredecessors.Two G}
    (best : TeamC12Swap.Maximal G P) : TeamC12Swap.Maximal G (reverse P) := by
  intro Q
  have base := best Q
  unfold TeamC12Swap.pairWeight at base ⊢
  dsimp only [reverse]
  rw [Nat.add_comm ((relation G).degreeIn (List.finRange 13) P.second)]
  exact base

theorem base : TeamC12Hamiltonian.Base13 := by
  intro G _ dense hamiltonian
  by_contra avoid
  obtain ⟨P,best⟩ := TeamC12Swap.recruit_maximal G hamiltonian avoid dense
  let A := contacts G P.retained P.first
  let B := contacts G P.retained P.second
  have ha : Disjoint A (shift A 1) := separated G P.retained P.first P.freshFirst avoid
  have hb : Disjoint B (shift B 1) := separated G P.retained P.second P.freshSecond avoid
  have ab : Disjoint (shift A 2) B :=
    cross G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge avoid
  have ba : Disjoint (shift B 2) A :=
    cross G P.retained P.second P.first P.different.symm P.freshSecond P.freshFirst
      ((relation G).symmetric P.edge) avoid
  have abs : Disjoint (shift A (-2)) B := by
    have p := (translate_disjoint (d:=(-2:I)) ba).symm
    rw [shift_add,show (-2:I)+2=0 by decide,shift_zero] at p
    exact p
  have bound := upper_pair ha hb ab abs
  have credit : TeamC12Swap.pairWeight G P.first P.second=A.card+B.card+2 :=
    weight_eq G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge
  have w := P.lower
  change 13-3≤TeamC12Swap.pairWeight G P.first P.second at w
  by_cases small : A.card+B.card=8
  · have weight : TeamC12Swap.pairWeight G P.first P.second=10 := by omega
    have low := low_sum_cap (deg:=rimDeg G P.retained) ha hb ab ba small
      (general G P avoid) (fun i h=>by simpa only [weight] using cheap G P best i h)
    have edges := edge_sum G P.retained P.first P.second P.different P.freshFirst P.freshSecond
    rw [weight] at edges
    omega
  have weight : TeamC12Swap.pairWeight G P.first P.second=11 := by omega
  rcases normalize_high ha hb ab abs (by omega) with ⟨d,pa,pb⟩|⟨d,pb,pa⟩
  · have e := high G P best avoid d pa pb weight
    omega
  have wt : TeamC12Swap.pairWeight G (reverse P).first (reverse P).second=11 := by
    simpa only [TeamC12Swap.pairWeight,reverse,Nat.add_comm] using weight
  have e := high G (reverse P) (reversed_best best) avoid d pb pa wt
  omega

#print axioms base
end Erdos556External.TeamC12Base


/-! Exceptional starting bounds for the C12 exterior-block induction. -/
namespace Erdos556External.TeamC12Seeds

open RamseyC9 ExteriorBlockReduction TeamC12SeedPrelude
set_option autoImplicit false

theorem contains {n : Nat} (G : Graph n) (limit : n≤23)
    (dense : NearQuarter 0 G) (edgeMinimum : 11*(n-1)<2*G.edgeCount) :
    ContainsExact G 12 := by
  by_contra absent
  have long := long_cycle G edgeMinimum
  have over : G.HasCycleAtLeast 13 := by
    obtain ⟨c,bound,cycle,distinct,rim⟩ := long
    by_cases exactLength : c=12
    · subst c
      exact (absent ⟨cycle,distinct,rim⟩).elim
    exact ⟨c,by omega,cycle,distinct,rim⟩
  obtain ⟨s,labels,inj,sizeLow,sizeHigh,remaining,terminal⟩ :=
    exists_terminal_induced G (by decide) dense over
  apply absent
  apply exact_cycle_of_induced G labels inj
  by_cases split : BoolBipartite (G.induced labels)
  · apply TeamC12Bipartite.bipartite (G.induced labels) sizeLow remaining split
    rcases terminal with spanning | ⟨_,cycle⟩
    · obtain ⟨vertices,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,vertices,distinct,rim⟩
    · exact cycle
  · exact TeamC12Hamiltonian.hamiltonian TeamC12Base.base (G.induced labels)
      sizeLow (sizeHigh.trans limit) remaining split
      (terminal.resolve_right (fun alternative => split alternative.1))

theorem order22 (G : Graph 22) (absent : ¬ContainsExact G 12) : G.edgeCount≤115 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

theorem order23 (G : Graph 23) (absent : ¬ContainsExact G 12) : G.edgeCount≤122 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

#check order22
#check order23
#print axioms order22
#print axioms order23

end Erdos556External.TeamC12Seeds

namespace Erdos556External.TeamSmallEvenSeeds
open RamseyC9 ExteriorBlockReduction

theorem orders (n : Nat) (allowed : n=12 ∨ n=14 ∨ n=16 ∨ n=18) :
    (∀ G : Graph (2*n-2), ¬ContainsExact G n → G.edgeCount ≤ (n-1)*(2*n-3)/2) ∧
    (∀ G : Graph (2*n-1), ¬ContainsExact G n → G.edgeCount ≤ (n-1)^2+1) := by
  rcases allowed with rfl|rfl|rfl|rfl
  · exact ⟨TeamC12Seeds.order22,TeamC12Seeds.order23⟩
  · exact ⟨TeamC14Seeds.order26,TeamC14Seeds.order27⟩
  · exact ⟨TeamC16Seeds.order30,TeamC16Seeds.order31⟩
  exact ⟨TeamC18Seeds.order34,TeamC18Seeds.order35⟩

#print axioms orders
end Erdos556External.TeamSmallEvenSeeds
