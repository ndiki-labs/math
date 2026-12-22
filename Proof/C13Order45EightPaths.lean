module
import all C13Order45ThreeMarkedCuts
import all C13SmallCliqueMarkedPathBound

/-! Christian Hissibini, private. A dense four-partite-bound eight-vertex
piece has a Hamilton path from every vertex. An outside marked edge would
extend that path to a forbidden length-eight return. -/
namespace Erdos556External.C13Order45EightPaths

open RamseyC12 C12RostaFrame C13PathsOnDisjointSets C13CliqueTenRowLedger
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
open C13PartitionEdgeLedger (directed)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem divided : ∀ s : Fin 9,0<s.val → s.val<8 →
    SimpleGraph.turanNumber s.val 4+SimpleGraph.turanNumber (8-s.val) 4<21 := by
  simp only [SimpleGraph.turanNumber_eq]
  decide +kernel

theorem prescribed {n : Nat} (G : Graph n) (S : Finset (Fin n)) (eight : S.card=8)
    (absent : ¬∃ K : Fin 5 ↪ Fin n,∀ i j,i≠j→G.adj (K i) (K j)=true)
    (dense : 21≤G.edgeCountIn S.toList) {start : Fin n} (atStart : start∈S) :
    ∃ finish,Nonempty (On (relation G) 7 start finish (↑S : Set (Fin n))) := by
  classical
  let existsPath (p : Nat) := ∃ x y,Nonempty (On (relation G) p x y (↑S : Set (Fin n)))
  let p := Nat.findGreatest existsPath 7
  have pFit : p≤7 := Nat.findGreatest_le _
  have minDegree (v : Fin n) (hv : v∈S) : 3≤(row G S v).card := by
    have upper := C13Order45TuranReturn.inducedCap (r:=4) G (S.erase v) absent
    rw [Finset.card_erase_of_mem hv,eight,show SimpleGraph.turanNumber (8-1) 4=18 by
      rw [SimpleGraph.turanNumber_eq];decide] at upper
    have erased := (lowerDelete%) G S hv
    have fits : (row G (S.erase v) v).card≤(row G S v).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    omega
  obtain ⟨s,⟨L⟩⟩ := (priorTuran% C13Order45ThreeMarkedCuts Erdos556External.C13Order45ThreeMarkedCuts.from_degree)
    G S minDegree atStart
  have seed : existsPath 3 := ⟨start,s,⟨L⟩⟩
  have pMin : 3≤p := Nat.le_findGreatest (by decide) seed
  obtain ⟨x,y,⟨P⟩⟩ := Nat.findGreatest_spec (by decide : 3≤7) seed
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
    by_cases room : p+1≤7
    · have found := Nat.le_findGreatest room (show existsPath (p+1) from ⟨a,b,next⟩)
      change p+1≤p at found
      omega
    obtain ⟨N⟩ := next
    let emb : Fin (p+2) ↪ Fin n := ⟨N.path.vertex,N.path.injective⟩
    have sub : Finset.univ.map emb⊆S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact N.contained i
    have bound := Finset.card_le_card sub
    rw [Finset.card_map,Finset.card_univ,Fintype.card_fin,eight] at bound
    omega
  let Q : On (relation G) p y x (↑S : Set (Fin n)) :=
    ⟨P.path.reverse,fun i=>by simpa only [RamseyC9.Graph.SimplePath.reverse] using P.contained i.rev⟩
  have endpoint {w : Fin n} (near : w∈row G S y) : w∈A := by
    obtain ⟨wS,yw⟩ := Finset.mem_filter.mp near
    by_contra miss
    exact impossible ((priorTuran% C13SmallCliqueMarkedPathBound Erdos556External.C13SmallCliqueMarkedPathBound.tip) P wS (fun h=>miss ((inA w).mpr h)) yw)
  have beginning {w : Fin n} (near : w∈row G S x) : w∈A := by
    obtain ⟨wS,xw⟩ := Finset.mem_filter.mp near
    by_contra miss
    have no : w∉Set.range Q.path.vertex := by
      rintro ⟨i,eq⟩
      exact miss ((inA w).mpr ⟨i.rev,eq⟩)
    exact impossible ((priorTuran% C13SmallCliqueMarkedPathBound Erdos556External.C13SmallCliqueMarkedPathBound.tip) Q wS no xw)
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
  have degEnds : 8≤(row G S x).card+(row G S y).card := by
    have xS := head_mem P
    have yS := tail_mem P
    have different : x≠y := fun same=>by
      have eq := P.path.injective (P.path.first.trans (same.trans P.path.last.symm))
      have len := congrArg Fin.val eq
      change 0=p at len
      omega
    have yAfter : y∈S.erase x := Finset.mem_erase.mpr ⟨different.symm,yS⟩
    have cutX := (lowerDelete%) G S xS
    have cutY := (lowerDelete%) G (S.erase x) yAfter
    have limit := C13Order45TuranReturn.inducedCap (r:=4) G ((S.erase x).erase y) absent
    rw [Finset.card_erase_of_mem yAfter,Finset.card_erase_of_mem xS,eight,
      show SimpleGraph.turanNumber (8-1-1) 4=13 by rw [SimpleGraph.turanNumber_eq];decide] at limit
    have smaller : (row G (S.erase x) y).card≤(row G S y).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    omega
  have sum : p<first.card+last.card := by omega
  have all : (first∪last).card≤p := by simpa using Finset.card_le_univ (first∪last)
  have balance := Finset.card_union_add_card_inter first last
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<(first∩last).card by omega)
  obtain ⟨hiFirst,hiLast⟩ := Finset.mem_inter.mp hi
  have head := (Finset.mem_filter.mp hiFirst).2
  have tail := (Finset.mem_filter.mp hiLast).2
  obtain ⟨R,support⟩ := (priorTuran% C13SmallCliqueMarkedPathBound Erdos556External.C13SmallCliqueMarkedPathBound.cycle) P.path i head ((G.symm _ _).trans tail)
  let B := S\A
  have sep : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb=>(Finset.mem_sdiff.mp hb).2 ha)
  have cover := Finset.union_sdiff_of_subset aInside
  have closed (a : Fin n) (ha : a∈A) (b : Fin n) (hb : b∈B) : ¬(relation G).Adj a b := by
    intro edge
    obtain ⟨l,same⟩ := (show a∈Set.range R.vertices by rw [support];exact (inA a).mp ha)
    let beginning := cycleStep l 1
    have rotation : cycleStep beginning p=l := by
      apply Fin.ext
      change ((l.val+1)%(p+1)+p)%(p+1)=l.val
      rw [Nat.add_comm ((l.val+1)%(p+1)) p,Nat.add_mod_mod,
        show p+(l.val+1)=l.val+(p+1) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt l.isLt]
    obtain ⟨arc⟩ := rim G R (by omega : p<p+1) (Or.inl rotation)
    let on : On (relation G) p (R.vertices beginning) (R.vertices l) (↑S : Set (Fin n)) :=
      ⟨arc.path,fun t=>aInside ((inA _).mpr (support ▸ arc.contained t))⟩
    have notIn : b∉A := (Finset.mem_sdiff.mp hb).2
    have fresh : b∉Set.range on.path.vertex := by
      rintro ⟨t,meet⟩
      have lives : on.path.vertex t∈Set.range R.vertices := arc.contained t
      exact notIn ((inA b).mpr (support ▸ (meet ▸ lives)))
    exact impossible ((priorTuran% C13SmallCliqueMarkedPathBound Erdos556External.C13SmallCliqueMarkedPathBound.tip)
      on (Finset.mem_sdiff.mp hb).1 fresh (same.symm ▸ edge))
  have p7 : p=7 := by
    by_contra! short
    have count := Finset.card_union_of_disjoint sep
    rw [cover,eight] at count
    have split := (liveEdgeSplit%) G A B sep
    have cross : directed G A B=0 := by
      unfold directed
      apply Finset.sum_eq_zero
      intro a aA
      apply Finset.sum_eq_zero
      intro b bB
      exact ite_eq_right (closed a aA b bB)
    rw [cover,cross,Nat.add_zero] at split
    have capA := C13Order45TuranReturn.inducedCap (r:=4) G A absent
    have capB := C13Order45TuranReturn.inducedCap (r:=4) G B absent
    have limit := divided ⟨A.card,by omega⟩ (by change 0<A.card;omega) (by change A.card<8;omega)
    change SimpleGraph.turanNumber A.card 4+SimpleGraph.turanNumber (8-A.card) 4<21 at limit
    rw [show 8-A.card=B.card by omega] at limit
    omega
  have startA : start∈A := by
    by_contra bad
    have outside : start∈B := Finset.mem_sdiff.mpr ⟨atStart,bad⟩
    have sizes := Finset.card_union_of_disjoint sep
    rw [cover,eight] at sizes
    have more := Finset.card_pos.mpr ⟨start,outside⟩
    omega
  obtain ⟨l,same⟩ := (show start∈Set.range R.vertices by rw [support];exact (inA start).mp startA)
  obtain ⟨arc⟩ := rim G R (by omega : p<p+1) (Or.inl rfl : cycleStep l p=cycleStep l p ∨ _)
  let route : On (relation G) p (R.vertices l) (R.vertices (cycleStep l p)) (↑S : Set (Fin n)) :=
    ⟨arc.path,fun t=>aInside ((inA _).mpr (support ▸ arc.contained t))⟩
  exact ⟨_,⟨p7 ▸ same ▸ route⟩⟩

#print axioms prescribed
end Erdos556External.C13Order45EightPaths
