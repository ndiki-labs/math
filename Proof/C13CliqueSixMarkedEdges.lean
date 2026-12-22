module
import Mathlib.Data.Finset.Basic
public meta import Lean.PrivateName
import all C13CliqueSevenLongRows
import all C13CliqueNineLongBudget
import all C13CliqueRestrictedEar

/-! Christian Hissibini, private. The path extremal bound needed
for the marked vertices of the long six-clique return. -/
namespace Erdos556External.C13CliqueSixMarkedEdges

open RamseyC12 C12RostaFrame C13PathsOnDisjointSets C13CliqueTenRowLedger
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
open C13PartitionEdgeLedger (directed)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "markedSixSplit%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))

def Free {n : Nat} (G : Graph n) (S : Finset (Fin n)) : Prop :=
  ∀ x y,¬Nonempty (On (relation G) 6 x y (↑S : Set (Fin n)))

private theorem staysFree {n : Nat} {G : Graph n} {S T : Finset (Fin n)}
    (free : Free G S) (subset : T⊆S) : Free G T := by
  rintro a b ⟨path⟩
  exact free a b ⟨⟨path.path,fun i=>subset (path.contained i)⟩⟩

private theorem tip_new {n p : Nat} {G : Graph n} {S : Finset (Fin n)} {x y z : Fin n}
    (P : On (relation G) p x y (↑S : Set (Fin n))) (hz : z∈S)
    (fresh : z∉Set.range P.path.vertex) (edge : G.adj y z=true) :
    Nonempty (On (relation G) (p+1) x z (↑S : Set (Fin n))) := by
  let Q := P.path.snoc z (fun i eq=>fresh ⟨i,eq⟩) edge
  refine ⟨⟨Q,?_⟩⟩
  intro i
  induction i using Fin.lastCases with
  | last => rw [Q.last];exact hz
  | cast j =>
    have old : Q.vertex j.castSucc=P.path.vertex j := by simp [Q,RamseyC9.Graph.SimplePath.snoc]
    rw [old]
    exact P.contained j

private theorem rim_component {n : Nat} (G : Graph n) (S : Finset (Fin n)) (nonempty : S.Nonempty)
    (free : Free G S) (minimum : ∀ z∈S,3 ≤ (row G S z).card) :
    ∃ A : Finset (Fin n),A⊆S ∧ 1 ≤ A.card ∧ A.card ≤ 6 ∧
      ∀ x∈A,∀ y∈S\A,G.adj x y≠true := by
  classical
  let existsPath (p : Nat) := ∃ x y,Nonempty (On (relation G) p x y (↑S : Set (Fin n)))
  let p := Nat.findGreatest existsPath 5
  have pFit : p ≤ 5 := Nat.findGreatest_le 5
  obtain ⟨z,zS⟩ := nonempty
  have seed : existsPath 0 :=
    ⟨z,z,⟨⟨RamseyC9.Graph.SimplePath.single (relation G) z,fun _=>zS⟩⟩⟩
  have chosen : existsPath p := Nat.findGreatest_spec (by decide : 0 ≤ 5) seed
  obtain ⟨x,y,⟨P⟩⟩ := chosen
  let V : Fin (p+1) ↪ Fin n := ⟨P.path.vertex,P.path.injective⟩
  let A := Finset.univ.map V
  have aCount : A.card=p+1 := by simp [A]
  have aInside : A⊆S := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hw
    exact P.contained i
  have inA (w : Fin n) : w∈A ↔ w∈Set.range P.path.vertex := by simp [A,V,Set.mem_range]
  have impossible {a b : Fin n} (next : Nonempty (On (relation G) (p+1) a b (↑S : Set (Fin n)))) :
      False := by
    by_cases room : p+1 ≤ 5
    · have found := Nat.le_findGreatest room (show existsPath (p+1) from ⟨a,b,next⟩)
      change p+1 ≤ p at found
      omega
    have exactSix : p+1=6 := by omega
    exact free a b (exactSix ▸ next)
  have endpoint (w : Fin n) (inRow : w∈row G S y) : w∈A := by
    obtain ⟨wS,yw⟩ := Finset.mem_filter.mp inRow
    by_contra miss
    exact impossible (tip_new P wS (fun h=>miss ((inA w).mpr h)) yw)
  let Q : On (relation G) p y x (↑S : Set (Fin n)) :=
    ⟨P.path.reverse,fun i=>by simpa only [RamseyC9.Graph.SimplePath.reverse] using P.contained i.rev⟩
  have beginning (w : Fin n) (inRow : w∈row G S x) : w∈A := by
    obtain ⟨wS,xw⟩ := Finset.mem_filter.mp inRow
    by_contra miss
    have no : w∉Set.range Q.path.vertex := by
      rintro ⟨i,eq⟩
      exact miss ((inA w).mpr ⟨i.rev,eq⟩)
    exact impossible (tip_new Q wS no xw)
  have yA : y∈A := (inA y).mpr ⟨Fin.last p,P.path.last⟩
  have xA : x∈A := (inA x).mpr ⟨0,P.path.first⟩
  have yS := aInside yA
  have xS := aInside xA
  have subset : row G S y⊆A.erase y := by
    intro w hw
    have edge := (Finset.mem_filter.mp hw).2
    have ne : w≠y := by rintro rfl;simp [G.loopless] at edge
    exact Finset.mem_erase.mpr ⟨ne,endpoint w hw⟩
  have er := Finset.card_le_card subset
  rw [Finset.card_erase_of_mem yA,aCount] at er
  have large : 3 ≤ p := by have h := minimum y yS;omega
  let last := Fin.last p
  have sep : x≠y := by
    intro e
    have h := congrArg Fin.val (P.path.injective (P.path.first.trans (e.trans P.path.last.symm)))
    change 0=p at h
    omega
  have cycle : ∃ R : Rim G (p+1),Set.range R.vertices=Set.range P.path.vertex := by
    let X := (Finset.univ : Finset (Fin p)).filter (fun i=>G.adj x (V i.succ)=true)
    let Y := (Finset.univ : Finset (Fin p)).filter (fun i=>G.adj y (V i.castSucc)=true)
    let succMap : Fin p ↪ Fin n := ⟨fun i=>V i.succ,V.injective.comp (Fin.succ_injective p)⟩
    let castMap : Fin p ↪ Fin n := ⟨fun i=>V i.castSucc,V.injective.comp (Fin.castSucc_injective p)⟩
    have xCover : row G S x⊆X.map succMap := by
      intro w hw
      obtain ⟨i,eq⟩ := (inA w).mp (beginning w hw)
      have edge := (Finset.mem_filter.mp hw).2
      have pos : 0 < i.val := by
        by_contra! h
        have i0 : i=(0 : Fin (p+1)) := Fin.ext (by change i.val=0;omega)
        rw [i0] at eq
        have same := P.path.first.symm.trans eq
        rw [←same,G.loopless] at edge
        cases edge
      let j : Fin p := ⟨i.val-1,by have := i.isLt;omega⟩
      have all : j.succ=i := Fin.ext (by change i.val-1+1=i.val;omega)
      have hit : j∈X := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [all];change G.adj _ (P.path.vertex i)=true;rw [eq];exact edge⟩
      exact Finset.mem_map.mpr ⟨j,hit,by change V j.succ=w;rw [all];exact eq⟩
    have yCover : row G S y⊆Y.map castMap := by
      intro w hw
      obtain ⟨i,eq⟩ := (inA w).mp (endpoint w hw)
      have edge := (Finset.mem_filter.mp hw).2
      have earlier : i.val<p := by
        by_contra! h
        have iLast : i=Fin.last p := Fin.ext (by have := i.isLt;change i.val=p;omega)
        rw [iLast,P.path.last] at eq
        rw [←eq,G.loopless] at edge
        cases edge
      let j : Fin p := ⟨i.val,earlier⟩
      have all : j.castSucc=i := Fin.ext rfl
      have hit : j∈Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [all];change G.adj _ (P.path.vertex i)=true;rw [eq];exact edge⟩
      exact Finset.mem_map.mpr ⟨j,hit,by change V j.castSucc=w;rw [all];exact eq⟩
    have xSize := Finset.card_le_card xCover
    have ySize := Finset.card_le_card yCover
    rw [Finset.card_map] at xSize ySize
    have dx := minimum x xS
    have dy := minimum y yS
    have take := Finset.card_le_univ (X∪Y)
    rw [Fintype.card_fin] at take
    have count := Finset.card_union_add_card_inter X Y
    obtain ⟨cut,both⟩ := Finset.card_pos.mp (show 0<(X∩Y).card by omega)
    obtain ⟨atX,atY⟩ := Finset.mem_inter.mp both
    have ex : G.adj x (V cut.succ)=true := (Finset.mem_filter.mp atX).2
    have ey : G.adj y (V cut.castSucc)=true := (Finset.mem_filter.mp atY).2
    let initial :=  C13CliqueRestrictedEar.segment P.path 0 cut.castSucc (Nat.zero_le _)
    let suffix := C13CliqueRestrictedEar.segment P.path cut.succ last (by change cut.val+1≤p;have := cut.isLt;omega)
    let backwards : On (relation G) (p-(cut.val+1)) (P.path.vertex last) (P.path.vertex cut.succ)
        (C13CliqueRestrictedEar.Interval P.path cut.succ last) :=
      ⟨suffix.path.reverse,fun i=>by simpa only [RamseyC9.Graph.SimplePath.reverse] using suffix.contained i.rev⟩
    have separate : Disjoint (C13CliqueRestrictedEar.Interval P.path 0 cut.castSucc)
        (C13CliqueRestrictedEar.Interval P.path cut.succ last) :=
      C13CliqueRestrictedEar.disjoint P.path 0 cut.castSucc cut.succ last (by change cut.val<cut.val+1;omega)
    have joinEdge : G.adj (P.path.vertex cut.castSucc) (P.path.vertex last)=true := by
      rw [P.path.last]
      exact (G.symm _ _).trans ey
    let joined := connect initial backwards separate joinEdge
    have lengthEq : cut.val-0+1+(p-(cut.val+1))=p := by have := cut.isLt;omega
    let start := P.path.vertex (0 : Fin (p+1))
    let finish := P.path.vertex cut.succ
    let castPath {q : Nat} (h : q=p) (path : (relation G).SimplePath q start finish) :
        (relation G).SimplePath p start finish := h ▸ path
    let walk := castPath lengthEq joined.path
    have lastEdge : G.adj finish start=true := by
      have startEq : start=x := P.path.first
      rw [startEq]
      exact (G.symm _ _).trans ex
    let Q : Rim G (p+1) := ⟨⟨walk.vertex,walk.injective⟩,fun i j next=>by
      have step : cycleStep i 1=j := Fin.ext next.symm
      have path := (relation G).cycle_embedding_of_closed_path walk lastEdge i
      rw [step] at path
      exact path⟩
    have contains (i : Fin (p+1)) : walk.vertex i∈A := by
      have cover : ∀ j,joined.path.vertex j∈A := by
        intro j
        rcases joined.contained j with left|right
        · obtain ⟨t,_,_,eq⟩ := left
          exact (inA _).mpr ⟨t,eq⟩
        obtain ⟨t,_,_,eq⟩ := right
        exact (inA _).mpr ⟨t,eq⟩
      have apply_cast {q : Nat} (h : q=p) (path : (relation G).SimplePath q start finish)
          (hq : ∀ j,path.vertex j∈A) :
          ∀ j : Fin (p+1),(castPath h path).vertex j∈A := by
        subst q
        exact hq
      exact apply_cast lengthEq joined.path cover i
    let T := Finset.univ.map Q.vertices
    have sub : T⊆A := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact contains i
    have size : T.card=A.card := by simp [T,aCount]
    have exactSet := Finset.eq_of_subset_of_card_le sub size.ge
    refine ⟨Q,?_⟩
    ext w
    have tag : w∈Set.range Q.vertices ↔ w∈T := by simp [T,Set.mem_range]
    rw [tag,exactSet,inA]
  obtain ⟨R,support⟩ := cycle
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
  obtain ⟨arc⟩ := C13PathsOnDisjointSets.rim G R (by omega : p < p+1) (Or.inl rotation)
  let on : On (relation G) p (R.vertices start) (R.vertices i) (↑S : Set (Fin n)) :=
    ⟨arc.path,fun j=>aInside ((inA _).mpr (support ▸ arc.contained j))⟩
  have fresh : b∉Set.range on.path.vertex := by
    rintro ⟨j,meet⟩
    have lives : on.path.vertex j∈Set.range R.vertices := arc.contained j
    exact notIn ((inA b).mpr (support ▸ (meet ▸ lives)))
  have e : G.adj (R.vertices i) b=true := eq.symm ▸ edge
  exact impossible (tip_new on inS fresh e)

theorem paid {n : Nat} (G : Graph n) (S : Finset (Fin n)) (free : Free G S) :
    2*G.edgeCountIn S.toList ≤ 5*S.card := by
  classical
  let claim (T : Finset (Fin n)) := Free G T → 2*G.edgeCountIn T.toList ≤ 5*T.card
  suffices claim S from this free
  refine Finset.strongInductionOn (p:=claim) S ?_
  intro T ih free
  by_cases empty : T=∅
  · simp [empty,Graph.edgeCountIn]
  by_cases light : ∃ z∈T,(row G T z).card ≤ 2
  · obtain ⟨z,hz,degree⟩ := light
    let R := T.erase z
    have inclusion : R⊆T := Finset.erase_subset _ _
    have smaller : R⊂T := Finset.erase_ssubset hz
    have rem := ih R smaller (staysFree free inclusion)
    have cover : ({z} : Finset (Fin n))∪R=T := by rw [Finset.singleton_union];exact Finset.insert_erase hz
    have sep : Disjoint ({z} : Finset (Fin n)) R := Finset.disjoint_left.mpr (by
      intro x hx hr
      obtain rfl := Finset.mem_singleton.mp hx
      exact (Finset.notMem_erase _ _) hr)
    have tally := (markedSixSplit%) G {z} R sep
    rw [cover,directed_rows,Finset.sum_singleton] at tally
    have small : G.edgeCountIn ({z} : Finset (Fin n)).toList=0 := by simp [Graph.edgeCountIn,Graph.degreeIn]
    have rowCap : (row G R z).card ≤ (row G T z).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ inclusion)
    have count : R.card+1=T.card := Finset.card_erase_add_one hz
    omega
  push Not at light
  obtain ⟨A,inside,positive,small,closed⟩ :=
    rim_component G T (Finset.nonempty_iff_ne_empty.mpr empty) free (fun _ hz=>light _ hz)
  let R := T\A
  have cover : A∪R=T := Finset.union_sdiff_of_subset inside
  have sep : Disjoint A R := Finset.disjoint_left.mpr (fun _ h hr=>(Finset.mem_sdiff.mp hr).2 h)
  have count := Finset.card_union_of_disjoint sep
  rw [cover] at count
  have includeR : R⊆T := Finset.sdiff_subset
  have smaller : R⊂T := Finset.ssubset_iff_subset_ne.mpr ⟨includeR,fun eq=>by rw [eq] at count;omega⟩
  have ext := ih R smaller (staysFree free includeR)
  have tally := (markedSixSplit%) G A R sep
  rw [cover] at tally
  have zero : directed G A R=0 := by
    unfold directed
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    exact ite_eq_right (closed x hx y hy)
  have cap := C13CliqueNineShortBudget.edges_cap G A
  have numeric : ∀ i : Fin 7,2*(RamseyC9.edgePairs i.val).length ≤ 5*i.val := by decide +kernel
  have inner : 2*G.edgeCountIn A.toList≤5*A.card := (Nat.mul_le_mul_left 2 cap).trans (numeric ⟨A.card,by omega⟩)
  omega

#print axioms paid
end Erdos556External.C13CliqueSixMarkedEdges
