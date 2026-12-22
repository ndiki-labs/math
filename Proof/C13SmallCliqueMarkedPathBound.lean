module
import Mathlib.Data.Finset.Basic
import all C13ColourSmallCliqueCoreFrontier

/-! Christian Hissibini, private. The path extremal bound on the
marked exterior. Use the endpoint overlap of a longest path and then
peel vertices or remove an entire component. -/
namespace Erdos556External.C13SmallCliqueMarkedPathBound

open RamseyC12 C12RostaFrame C13PathsOnDisjointSets C13CliqueTenRowLedger
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
open C13PartitionEdgeLedger (directed)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

def Free {n : Nat} (G : Graph n) (S : Finset (Fin n)) (k : Nat) : Prop :=
  ∀ x y,¬Nonempty (On (relation G) k x y (↑S : Set (Fin n)))

private theorem cycle {n p : Nat} {G : Graph n} {x y : Fin n}
    (P : (relation G).SimplePath p x y) (j : Fin p)
    (head : G.adj x (P.vertex j.succ)=true) (tail : G.adj (P.vertex j.castSucc) y=true) :
    ∃ R : Rim G (p+1),Set.range R.vertices=Set.range P.vertex := by
  let w (i : Fin (p+1)) : Fin (p+1) :=
    ⟨if i.val≤j.val then i.val else p+j.val+1-i.val,by
      have _ := j.isLt
      have _ := i.isLt
      split <;> omega⟩
  have initial (i : Fin (p+1)) (early : i.val≤j.val) : (w i).val=i.val := by
    simp only [w,early,ite_true]
  have reversed (i : Fin (p+1)) (late : j.val < i.val) : (w i).val=p+j.val+1-i.val := by
    simp only [w,show ¬i.val≤j.val by omega,ite_false]
  have invol : Function.Involutive w := by
    intro i
    apply Fin.ext
    have iFit := i.isLt
    by_cases early : i.val≤j.val
    · rw [initial (w i) (by rw [initial i early];exact early),initial i early]
    have val := reversed i (by omega)
    have beyond : j.val<(w i).val := by omega
    rw [reversed (w i) beyond,val]
    omega
  have consecutive {u v : Fin (p+1)} (next : u.val+1=v.val) : G.adj (P.vertex u) (P.vertex v)=true := by
    let i : Fin p := ⟨u.val,by have := v.isLt;omega⟩
    have first : i.castSucc=u := Fin.ext rfl
    have last : i.succ=v := Fin.ext next
    have edge : G.adj (P.vertex i.castSucc) (P.vertex i.succ)=true := P.consecutive i
    simpa only [first,last] using edge
  let R : Rim G (p+1) := ⟨⟨P.vertex∘w,P.injective.comp invol.injective⟩,by
    intro u v next
    change G.adj (P.vertex (w u)) (P.vertex (w v))=true
    have room := j.isLt
    have uTop := u.isLt
    by_cases finish : u.val=p
    · have vZero : v.val=0 := by rw [next,finish,Nat.mod_self]
      have wv : w v=0 := Fin.ext ((initial v (by omega)).trans vZero)
      have wu : w u=j.succ := Fin.ext (by rw [reversed u (by omega)];change p+j.val+1-u.val=j.val+1;omega)
      have start : P.vertex (0 : Fin (p+1))=x := P.first
      rw [wu,wv,start]
      exact (G.symm _ _).trans head
    have step : v.val=u.val+1 := next.trans (Nat.mod_eq_of_lt (by omega))
    by_cases early : v.val≤j.val
    · exact consecutive (by rw [initial u (by omega),initial v early];omega)
    by_cases splitHere : u.val=j.val
    · have wu : w u=j.castSucc := Fin.ext ((initial u (by omega)).trans splitHere)
      have wv : w v=Fin.last p := Fin.ext (by rw [reversed v (by omega)];change p+j.val+1-v.val=p;omega)
      rw [wu,wv,P.last]
      exact tail
    exact (G.symm _ _).trans (consecutive (by
      rw [reversed v (by omega),reversed u (by omega)]
      omega))⟩
  refine ⟨R,Set.Subset.antisymm ?_ ?_⟩
  · rintro z ⟨i,rfl⟩
    exact ⟨w i,rfl⟩
  rintro z ⟨i,rfl⟩
  exact ⟨w i,congrArg P.vertex (invol i)⟩

private theorem tip {n p : Nat} {G : Graph n} {S : Finset (Fin n)} {x y z : Fin n}
    (P : On (relation G) p x y (↑S : Set (Fin n))) (hz : z∈S)
    (fresh : z∉Set.range P.path.vertex) (edge : G.adj y z=true) :
    Nonempty (On (relation G) (p+1) x z (↑S : Set (Fin n))) :=
  (earOld% C13CliqueSevenMarkedEdges Erdos556External.C13CliqueSevenMarkedEdges.tip_new) P hz fresh edge

private theorem component {n k : Nat} (G : Graph n) (S : Finset (Fin n)) (nonempty : S.Nonempty)
    (positive : 1≤k) (free : Free G S k) (minimum : ∀ z∈S,k≤2*(row G S z).card) :
    ∃ A : Finset (Fin n),A⊆S ∧ 1≤A.card ∧ A.card≤k ∧
      ∀ x∈A,∀ y∈S\A,G.adj x y≠true := by
  classical
  let existsPath (p : Nat) := ∃ x y,Nonempty (On (relation G) p x y (↑S : Set (Fin n)))
  let p := Nat.findGreatest existsPath (k-1)
  have pFit : p≤k-1 := Nat.findGreatest_le _
  obtain ⟨z,zS⟩ := nonempty
  have seed : existsPath 0 := ⟨z,z,⟨⟨RamseyC9.Graph.SimplePath.single (relation G) z,fun _=>zS⟩⟩⟩
  obtain ⟨x,y,⟨P⟩⟩ := Nat.findGreatest_spec (Nat.zero_le (k-1)) seed
  let V : Fin (p+1) ↪ Fin n := ⟨P.path.vertex,P.path.injective⟩
  let A := Finset.univ.map V
  have aCount : A.card=p+1 := by simp [A]
  have aInside : A⊆S := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hw
    exact P.contained i
  have inA (w : Fin n) : w∈A ↔ w∈Set.range P.path.vertex := by
    change (w∈Finset.univ.map V) ↔ _
    constructor
    · rintro mem
      obtain ⟨i,_,eq⟩ := Finset.mem_map.mp mem
      exact ⟨i,eq⟩
    rintro ⟨i,eq⟩
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩
  have impossible {a b : Fin n} (next : Nonempty (On (relation G) (p+1) a b (↑S : Set (Fin n)))) : False := by
    by_cases room : p+1≤k-1
    · have found := Nat.le_findGreatest room (show existsPath (p+1) from ⟨a,b,next⟩)
      change p+1≤p at found
      omega
    have length : p+1=k := by omega
    exact free a b (length ▸ next)
  let Q : On (relation G) p y x (↑S : Set (Fin n)) :=
    ⟨P.path.reverse,fun i=>by simpa only [RamseyC9.Graph.SimplePath.reverse] using P.contained i.rev⟩
  have endpoint {w : Fin n} (near : w∈row G S y) : w∈A := by
    obtain ⟨wS,yw⟩ := Finset.mem_filter.mp near
    by_contra miss
    exact impossible (tip P wS (fun h=>miss ((inA w).mpr h)) yw)
  have beginning {w : Fin n} (near : w∈row G S x) : w∈A := by
    obtain ⟨wS,xw⟩ := Finset.mem_filter.mp near
    by_contra miss
    have no : w∉Set.range Q.path.vertex := by
      rintro ⟨i,eq⟩
      exact miss ((inA w).mpr ⟨i.rev,eq⟩)
    exact impossible (tip Q wS no xw)
  let first := Finset.univ.filter (fun i : Fin p=>G.adj x (V i.succ)=true)
  let last := Finset.univ.filter (fun i : Fin p=>G.adj y (V i.castSucc)=true)
  have firstCount : (row G S x).card≤first.card := by
    let emb : Fin p ↪ Fin n := ⟨fun i=>V i.succ,V.injective.comp (Fin.succ_injective _)⟩
    have covers : row G S x⊆first.map emb := by
      intro w hw
      obtain ⟨i,rfl⟩ := (inA w).mp (beginning hw)
      have e := (Finset.mem_filter.mp hw).2
      have zero : i.val≠0 := by
        intro h
        have same : P.path.vertex i=x := (congrArg P.path.vertex (Fin.ext h : i=0)).trans P.path.first
        rw [same,G.loopless] at e
        cases e
      let j : Fin p := ⟨i.val-1,by have := i.isLt;omega⟩
      have eq : j.succ=i := Fin.ext (by change i.val-1+1=i.val;omega)
      have contact : G.adj x (V j.succ)=true := by rw [eq];exact e
      exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,contact⟩,congrArg V eq⟩
    simpa only [Finset.card_map] using Finset.card_le_card covers
  have lastCount : (row G S y).card≤last.card := by
    let emb : Fin p ↪ Fin n := ⟨fun i=>V i.castSucc,V.injective.comp (Fin.castSucc_injective _)⟩
    have covers : row G S y⊆last.map emb := by
      intro w hw
      obtain ⟨i,rfl⟩ := (inA w).mp (endpoint hw)
      have e := (Finset.mem_filter.mp hw).2
      have short : i.val<p := by
        by_contra! h
        have ilast : i=Fin.last p := Fin.ext (by have := i.isLt;change i.val=p;omega)
        have equal : P.path.vertex i=y := (congrArg P.path.vertex ilast).trans P.path.last
        rw [equal,G.loopless] at e
        cases e
      let j : Fin p := ⟨i.val,short⟩
      have eq : j.castSucc=i := Fin.ext rfl
      have contact : G.adj y (V j.castSucc)=true := by rw [eq];exact e
      exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,contact⟩,congrArg V eq⟩
    simpa only [Finset.card_map] using Finset.card_le_card covers
  have sum : p<first.card+last.card := by
    have left := minimum x (head_mem P)
    have right := minimum y (tail_mem P)
    omega
  have all : (first∪last).card≤p := by simpa using Finset.card_le_univ (first∪last)
  have balance := Finset.card_union_add_card_inter first last
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<(first∩last).card by omega)
  obtain ⟨hiFirst,hiLast⟩ := Finset.mem_inter.mp hi
  have head := (Finset.mem_filter.mp hiFirst).2
  have tail := (Finset.mem_filter.mp hiLast).2
  obtain ⟨R,support⟩ := cycle P.path i head ((G.symm _ _).trans tail)
  refine ⟨A,aInside,by omega,by omega,?_⟩
  intro a ha b hb edge
  have inS := (Finset.mem_sdiff.mp hb).1
  have notIn := (Finset.mem_sdiff.mp hb).2
  obtain ⟨i,eq⟩ := (show a∈Set.range R.vertices by rw [support];exact (inA a).mp ha)
  let start := cycleStep i 1
  have rotation : cycleStep start p=i := by
    apply Fin.ext
    change ((i.val+1)%(p+1)+p)%(p+1)=i.val
    rw [Nat.add_comm ((i.val+1)%(p+1)) p,Nat.add_mod_mod,
      show p+(i.val+1)=i.val+(p+1) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
  obtain ⟨arc⟩ := rim G R (by omega : p<p+1) (Or.inl rotation)
  let on : On (relation G) p (R.vertices start) (R.vertices i) (↑S : Set (Fin n)) :=
    ⟨arc.path,fun j=>aInside ((inA _).mpr (support ▸ arc.contained j))⟩
  have fresh : b∉Set.range on.path.vertex := by
    rintro ⟨j,meet⟩
    have lives : on.path.vertex j∈Set.range R.vertices := arc.contained j
    exact notIn ((inA b).mpr (support ▸ (meet ▸ lives)))
  have e : G.adj (R.vertices i) b=true := eq.symm ▸ edge
  exact impossible (tip on inS fresh e)

theorem paid {n k : Nat} (G : Graph n) (S : Finset (Fin n)) (positive : 1≤k) (free : Free G S k) :
    2*G.edgeCountIn S.toList≤(k-1)*S.card := by
  classical
  let claim (T : Finset (Fin n)) := Free G T k → 2*G.edgeCountIn T.toList≤(k-1)*T.card
  suffices claim S from this free
  refine Finset.strongInductionOn (p:=claim) S ?_
  intro T ih free
  have subFree {R : Finset (Fin n)} (sub : R⊆T) : Free G R k := by
    rintro u v ⟨P⟩
    exact free u v ⟨⟨P.path,fun i=>sub (P.contained i)⟩⟩
  by_cases empty : T=∅
  · simp [empty,Graph.edgeCountIn]
  by_cases light : ∃ z∈T,2*(row G T z).card≤k-1
  · obtain ⟨z,hz,degree⟩ := light
    let R := T.erase z
    have inclusion : R⊆T := Finset.erase_subset _ _
    have rem := ih R (Finset.erase_ssubset hz) (subFree inclusion)
    have cover : ({z} : Finset (Fin n))∪R=T := by rw [Finset.singleton_union];exact Finset.insert_erase hz
    have sep : Disjoint ({z} : Finset (Fin n)) R := Finset.disjoint_left.mpr (by
      intro x hx hr
      obtain rfl := Finset.mem_singleton.mp hx
      exact (Finset.notMem_erase _ _) hr)
    have tally := (liveEdgeSplit%) G {z} R sep
    rw [cover,directed_rows,Finset.sum_singleton] at tally
    have small : G.edgeCountIn ({z} : Finset (Fin n)).toList=0 := by simp [Graph.edgeCountIn,Graph.degreeIn]
    have rowCap : (row G R z).card≤(row G T z).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ inclusion)
    have count : R.card+1=T.card := Finset.card_erase_add_one hz
    rw [←count,Nat.mul_add,Nat.mul_one]
    omega
  push Not at light
  obtain ⟨A,inside,nonzero,small,closed⟩ :=
    component G T (Finset.nonempty_iff_ne_empty.mpr empty) positive free (fun x hx=>by have := light x hx;omega)
  let R := T\A
  have cover : A∪R=T := Finset.union_sdiff_of_subset inside
  have sep : Disjoint A R := Finset.disjoint_left.mpr (fun _ h hr=>(Finset.mem_sdiff.mp hr).2 h)
  have count := Finset.card_union_of_disjoint sep
  rw [cover] at count
  have includeR : R⊆T := Finset.sdiff_subset
  have smaller : R⊂T := Finset.ssubset_iff_subset_ne.mpr ⟨includeR,fun eq=>by rw [eq] at count;omega⟩
  have ext := ih R smaller (subFree includeR)
  have tally := (liveEdgeSplit%) G A R sep
  rw [cover] at tally
  have zero : directed G A R=0 := by
    unfold directed
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    exact ite_eq_right (closed x hx y hy)
  have complete : 2*G.edgeCountIn A.toList≤(A.card-1)*A.card := by
    rw [←C13PartitionEdgeLedger.diagonal,directed_rows]
    have each (x : Fin n) (hx : x∈A) : (row G A x).card≤A.card-1 := by
      have sub : row G A x⊆A.erase x := by
        intro y hy
        have h := Finset.mem_filter.mp hy
        have diff : y≠x := by rintro rfl;have e := h.2;rw [G.loopless] at e;cases e
        exact Finset.mem_erase.mpr ⟨diff,h.1⟩
      simpa only [Finset.card_erase_of_mem hx] using Finset.card_le_card sub
    have total := Finset.sum_le_sum (s:=A) each
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm A.card] using total
  have inner := complete.trans (Nat.mul_le_mul_right A.card (by omega : A.card-1≤k-1))
  rw [count,Nat.mul_add]
  omega

#print axioms paid
end Erdos556External.C13SmallCliqueMarkedPathBound
