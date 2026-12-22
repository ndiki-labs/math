module
import all Erdos556External.HFSAdjacentChords
import Mathlib.Algebra.Order.Ring.Int

/-! Private selected composed HFS3/4 predecessor recruitment, Christian Hissibini.
Source printed pages39/40; pointwise indicator charging replaces the interval
count. All cyclic edges and the adjacent exterior pair are recruited.
DRAFT, not yet compiled/qualified; no standalone helper admissions. -/
namespace Erdos556External.HFSPredecessorPair
open RamseyC9 ExteriorBlockReduction
open scoped Classical
set_option autoImplicit false

private theorem int_sum_perm {xs ys : List Int} (permutation : xs.Perm ys) : xs.sum=ys.sum := by
  induction permutation with
  | nil => rfl
  | cons a _ ih => simpa only [List.sum_cons] using congrArg (a+·) ih
  | swap a b xs => simp only [List.sum_cons];omega
  | trans _ _ first second => exact first.trans second

private theorem cast_sum (xs : List Nat) : (xs.sum:Int)=(xs.map (fun x : Nat=>(x:Int))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.sum_cons,List.map_cons,Nat.cast_add,ih]

private theorem sum_le {V : Type} (xs : List V) (f g : V → Int)
    (rows : ∀ x∈xs,f x≤g x) : (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head:=rows x (by simp)
    have tail:=ih (fun y hy=>rows y (List.mem_cons_of_mem x hy))
    simpa only [List.map_cons,List.sum_cons] using add_le_add head tail

private theorem sum_shift {n : Nat} (f : Fin n → Int) (q : Fin n) :
    ((List.finRange n).map (fun i=>f (cycleStep i q.val))).sum=
      ((List.finRange n).map f).sum := by
  have permutation := ((bondyFact% Erdos556External.BondyDegreeCount.labels_perm)
    (fun i : Fin n=>cycleStep i q.val)
    ((bondyFact% Erdos556External.BondyDegreeCount.shift_injective) q)).map f
  simpa only [List.map_map,Function.comp_def] using int_sum_perm permutation

private theorem sum_rows {V : Type} (xs : List V) (constant : Int) (f g h : V → Int) :
    (xs.map (fun x=>constant+g x+h x-2*f x)).sum=
      (xs.length:Int)*constant+(xs.map g).sum+(xs.map h).sum-2*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih]
    ring

private theorem configuration {n : Nat} (nine : 9≤n) (values : Fin n → Nat)
    (bounded : ∀ i,values i≤n)
    (dense : (n:Int)*((n:Int)-2)<(((List.finRange n).map values).sum:Int)) :
    ∃ i : Fin n,
      (n-1≤values i ∧ n-3≤values (cycleStep i (n-2)) ∧ n-3≤values (cycleStep i 2)) ∨
      (n≤values i ∧ (n-3≤values (cycleStep i (n-2)) ∨ n-3≤values (cycleStep i 2))) := by
  classical
  by_contra none
  let bad : Fin n → Int:=fun i=>if values i≤n-4 then 1 else 0
  have pointwise (i : Fin n) :
      (values i:Int)≤(n:Int)-2+bad (cycleStep i (n-2))+bad (cycleStep i 2)-2*bad i := by
    have bound:=bounded i
    have noFirst : ¬(n-1≤values i ∧ n-3≤values (cycleStep i (n-2)) ∧ n-3≤values (cycleStep i 2)) :=
      fun present=>none ⟨i,Or.inl present⟩
    have noSecond : ¬(n≤values i ∧ (n-3≤values (cycleStep i (n-2)) ∨ n-3≤values (cycleStep i 2))) :=
      fun present=>none ⟨i,Or.inr present⟩
    dsimp only [bad]
    split_ifs <;> omega
  have total := sum_le (List.finRange n) (fun i=>(values i:Int))
    (fun i=>(n:Int)-2+bad (cycleStep i (n-2))+bad (cycleStep i 2)-2*bad i)
    (fun i _=>pointwise i)
  rw [sum_rows] at total
  have back := sum_shift bad (⟨n-2,by omega⟩ : Fin n)
  have forward := sum_shift bad (⟨2,by omega⟩ : Fin n)
  change ((List.finRange n).map (fun i=>bad (cycleStep i (n-2)))).sum=_ at back
  change ((List.finRange n).map (fun i=>bad (cycleStep i 2))).sum=_ at forward
  rw [back,forward,List.length_finRange] at total
  have casted := cast_sum ((List.finRange n).map values)
  simp only [List.map_map,Function.comp_def] at casted
  omega

private noncomputable def vertexDegree {n : Nat} (G : Graph n) (v : Fin n) : Nat :=
  G.degreeIn (List.finRange n) v

private noncomputable def pairDegree {n : Nat} (G : Graph n) (i : Fin n) : Nat :=
  vertexDegree G (cycleStep i (n-1))+vertexDegree G i

private theorem zero_step {n : Nat} (i : Fin n) : cycleStep i 0=i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

private theorem step_wrap {n : Nat} (i : Fin n) (a b c : Nat) (sum : a+b=c+n) :
    cycleStep (cycleStep i a) b=cycleStep i c := by
  rw [cycleStep_add]
  apply Fin.ext
  change (i.val+(a+b))%n=(i.val+c)%n
  rw [sum,show i.val+(c+n)=(i.val+c)+n by omega,Nat.add_mod_right]

structure ExteriorPair {n : Nat} (G : Graph n) where
  cycle : Fin (n-2) → Fin n
  injective : Function.Injective cycle
  rim : ∀ j,G.Adj (cycle j) (cycle (Erdos556.next j))
  a : Fin n
  b : Fin n
  different : a≠b
  adjacent : G.Adj a b
  outsideA : ∀ j,a≠cycle j
  outsideB : ∀ j,b≠cycle j
  degrees : n-3≤G.degreeIn (List.finRange n) a+G.degreeIn (List.finRange n) b

private theorem arc_cycle {n : Nat} (G : Graph n) (nine : 9≤n)
    (rim : ∀ j,G.Adj j (cycleStep j 1)) (start : Fin n)
    (close : G.Adj (cycleStep start (n-3)) start)
    (degrees : n-3≤vertexDegree G (cycleStep start (n-2))+vertexDegree G (cycleStep start (n-1))) :
    Nonempty (ExteriorPair G) := by
  let indices : Fin (n-2) → Fin n:=fun j=>⟨j.val,by have:=j.isLt;omega⟩
  let cycle : Fin (n-2) → Fin n:=fun j=>cycleStep start j.val
  have injective : Function.Injective cycle := by
    intro j k same
    have equal := cycleRotation_injective start (show cycleStep start (indices j).val=cycleStep start (indices k).val from same)
    exact Fin.ext (congrArg (fun v : Fin n=>v.val) equal)
  have edges : ∀ j,G.Adj (cycle j) (cycle (Erdos556.next j)) := by
    intro j
    by_cases before : j.val+1<n-2
    · have nextValue : (Erdos556.next j).val=j.val+1 := Nat.mod_eq_of_lt before
      have actual := rim (cycleStep start j.val)
      rw [cycleStep_add] at actual
      simpa only [cycle,nextValue] using actual
    · have last : j.val=n-3 := by have:=j.isLt;omega
      have nextValue : (Erdos556.next j).val=0 := by
        change (j.val+1)%(n-2)=0
        rw [show j.val+1=n-2 by omega,Nat.mod_self]
      simpa only [cycle,last,nextValue,zero_step] using close
  let a:=cycleStep start (n-2)
  let b:=cycleStep start (n-1)
  have awayA : ∀ j,a≠cycle j := by
    intro j same
    have equal := cycleRotation_injective start
      (show cycleStep start (⟨n-2,by omega⟩ : Fin n).val=cycleStep start (indices j).val from same)
    have values:=congrArg Fin.val equal
    change n-2=j.val at values
    have:=j.isLt
    omega
  have awayB : ∀ j,b≠cycle j := by
    intro j same
    have equal := cycleRotation_injective start
      (show cycleStep start (⟨n-1,by omega⟩ : Fin n).val=cycleStep start (indices j).val from same)
    have values:=congrArg Fin.val equal
    change n-1=j.val at values
    have:=j.isLt
    omega
  have different : a≠b := by
    intro same
    have equal := cycleRotation_injective start
      (show cycleStep start (⟨n-2,by omega⟩ : Fin n).val=cycleStep start (⟨n-1,by omega⟩ : Fin n).val from same)
    have values:=congrArg (fun v : Fin n=>v.val) equal
    change n-2=n-1 at values
    omega
  have adjacent : G.Adj a b := by
    have actual:=rim a
    simpa only [a,b,cycleStep_add,show n-2+1=n-1 by omega] using actual
  exact ⟨⟨cycle,injective,edges,a,b,different,adjacent,awayA,awayB,degrees⟩⟩

theorem recruit {n : Nat} (G : Graph n) (nine : 9≤n)
    (rim : ∀ j,G.Adj j (cycleStep j 1)) (avoid : ¬ContainsExact G (n-1))
    (density : n*(n-2)<4*G.edgeCount) : Nonempty (ExteriorPair G) := by
  classical
  have normalized (i : Fin n) :
      pairDegree G i≤n ∧
      (n≤pairDegree G i →
        G.Adj (cycleStep i (n-1)) (cycleStep i (n-4)) ∧ G.Adj i (cycleStep i 3)) ∧
      (n-1≤pairDegree G i →
        G.Adj (cycleStep i (n-1)) (cycleStep i (n-4)) ∨ G.Adj i (cycleStep i 3)) := by
    simpa only [pairDegree,vertexDegree,zero_step] using
      HFSAdjacentChords.adjacent_chords G (by omega) rim avoid i
  have total : ((List.finRange n).map (pairDegree G)).sum=4*G.edgeCount := by
    let last : Fin n:=⟨n-1,by omega⟩
    have separated := (bondyFact% Erdos556External.BondyDegreeCount.sum_add)
      (List.finRange n) (fun i=>vertexDegree G (cycleStep i (n-1))) (vertexDegree G)
    have permutation := ((bondyFact% Erdos556External.BondyDegreeCount.labels_perm)
      (fun i : Fin n=>cycleStep i last.val)
      ((bondyFact% Erdos556External.BondyDegreeCount.shift_injective) last)).map (vertexDegree G)
    have shifted := (bondyFact% Erdos556External.BondyDegreeCount.sum_perm) permutation
    simp only [List.map_map,Function.comp_def] at shifted
    have handshake:=G.degree_sum (List.finRange n)
    rw [G.edgeCountIn_finRange] at handshake
    have shiftEq : ((List.finRange n).map (fun i=>vertexDegree G (cycleStep i (n-1)))).sum=
        ((List.finRange n).map (vertexDegree G)).sum := shifted
    change ((List.finRange n).map (pairDegree G)).sum=
      ((List.finRange n).map (fun i=>vertexDegree G (cycleStep i (n-1)))).sum+
        ((List.finRange n).map (vertexDegree G)).sum at separated
    rw [shiftEq] at separated
    change ((List.finRange n).map (vertexDegree G)).sum=2*G.edgeCount at handshake
    omega
  have lifted := Int.ofNat_lt.mpr density
  rw [←total] at lifted
  have castProduct : ((n*(n-2):Nat):Int)=(n:Int)*((n:Int)-2) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 2≤n)]
    rfl
  rw [castProduct] at lifted
  obtain ⟨i,configuration⟩ := configuration nine (pairDegree G) (fun i=>(normalized i).1) lifted
  have left (edge : G.Adj (cycleStep i (n-1)) (cycleStep i (n-4)))
      (budget : n-3≤pairDegree G (cycleStep i (n-2))) : Nonempty (ExteriorPair G) := by
    have finish:=step_wrap i (n-1) (n-3) (n-4) (by omega)
    have first:=step_wrap i (n-1) (n-2) (n-3) (by omega)
    have second:=step_wrap i (n-1) (n-1) (n-2) (by omega)
    have degreeFirst:=step_wrap i (n-2) (n-1) (n-3) (by omega)
    apply arc_cycle G nine rim (cycleStep i (n-1))
      (by simpa only [finish] using G.symmetric edge)
    simpa only [first,second,pairDegree,degreeFirst] using budget
  have right (edge : G.Adj i (cycleStep i 3))
      (budget : n-3≤pairDegree G (cycleStep i 2)) : Nonempty (ExteriorPair G) := by
    have finish:=step_wrap i 3 (n-3) 0 (by omega)
    have first:=step_wrap i 3 (n-2) 1 (by omega)
    have second:=step_wrap i 3 (n-1) 2 (by omega)
    have degreeFirst:=step_wrap i 2 (n-1) 1 (by omega)
    apply arc_cycle G nine rim (cycleStep i 3)
      (by simpa only [finish,zero_step] using edge)
    simpa only [first,second,pairDegree,degreeFirst] using budget
  rcases configuration with ⟨high,both⟩|⟨full,one⟩
  · rcases (normalized i).2.2 high with chordLeft|chordRight
    · exact left chordLeft both.1
    · exact right chordRight both.2
  · have chords:=(normalized i).2.1 full
    rcases one with back|forward
    · exact left chords.1 back
    · exact right chords.2 forward

#check recruit
#print axioms recruit
end Erdos556External.HFSPredecessorPair
