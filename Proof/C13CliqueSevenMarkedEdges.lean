module
import Mathlib.Data.Finset.Basic
public meta import Lean.PrivateName
import all C13CliqueSevenLongRows
import all C13CliqueNineLongBudget

/-! Christian Hissibini, private. The path extremal bound needed
for the marked vertices of the long seven-clique return. -/
namespace Erdos556External.C13CliqueSevenMarkedEdges

open RamseyC12 C12RostaFrame C13PathsOnDisjointSets C13CliqueTenRowLedger
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
open C13PartitionEdgeLedger (directed)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "markedSplit%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))

def Free {n : Nat} (G : Graph n) (S : Finset (Fin n)) : Prop :=
  ∀ x y,¬Nonempty (On (relation G) 5 x y (↑S : Set (Fin n)))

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
    ∃ A : Finset (Fin n),A⊆S ∧ 1 ≤ A.card ∧ A.card ≤ 5 ∧
      ∀ x∈A,∀ y∈S\A,G.adj x y≠true := by
  classical
  let existsPath (p : Nat) := ∃ x y,Nonempty (On (relation G) p x y (↑S : Set (Fin n)))
  let p := Nat.findGreatest existsPath 4
  have pFit : p ≤ 4 := Nat.findGreatest_le 4
  obtain ⟨z,zS⟩ := nonempty
  have seed : existsPath 0 :=
    ⟨z,z,⟨⟨RamseyC9.Graph.SimplePath.single (relation G) z,fun _=>zS⟩⟩⟩
  have chosen : existsPath p := Nat.findGreatest_spec (by decide : 0 ≤ 4) seed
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
    by_cases room : p+1 ≤ 4
    · have found := Nat.le_findGreatest room (show existsPath (p+1) from ⟨a,b,next⟩)
      change p+1 ≤ p at found
      omega
    have exactFive : p+1=5 := by omega
    exact free a b (exactFive ▸ next)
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
  have cycle : ∃ k,k=p+1 ∧ ∃ R : Rim G k,Set.range R.vertices=Set.range P.path.vertex := by
    by_cases closes : G.adj y x=true
    · let R : Rim G (p+1) := ⟨V,fun i j next=>by
        have step : cycleStep i 1=j := Fin.ext next.symm
        have path := (relation G).cycle_embedding_of_closed_path P.path closes i
        rw [step] at path
        exact path⟩
      exact ⟨p+1,rfl,R,rfl⟩
    have middle (z : Fin n) (atZ : z∈A) (notX : z≠x) (notY : z≠y) :
        G.adj x z=true ∧ G.adj y z=true := by
      have need (w a : Fin n) (wA : w∈A) (aA : a∈A) (diff : w≠a) (zApart : z≠a) (zOther : z≠w)
          (none : G.adj w a≠true) (near : row G S w⊆A) :
          G.adj w z=true := by
        by_contra h
        let reduced := ((A.erase w).erase a).erase z
        have restrict : row G S w⊆reduced := by
          intro t ht
          have edge := (Finset.mem_filter.mp ht).2
          have tw : t≠w := by rintro rfl;simp [G.loopless] at edge
          have ta : t≠a := fun e=>none (e ▸ edge)
          have tz : t≠z := fun e=>h (e ▸ edge)
          exact Finset.mem_erase.mpr ⟨tz,Finset.mem_erase.mpr
            ⟨ta,Finset.mem_erase.mpr ⟨tw,near ht⟩⟩⟩
        have W := Finset.mem_erase.mpr ⟨diff.symm,aA⟩
        have Z := Finset.mem_erase.mpr ⟨zApart,Finset.mem_erase.mpr ⟨zOther,atZ⟩⟩
        have amount := Finset.card_le_card restrict
        change _ ≤ (((A.erase w).erase a).erase z).card at amount
        rw [Finset.card_erase_of_mem Z,Finset.card_erase_of_mem W,Finset.card_erase_of_mem wA,aCount] at amount
        have stock := minimum w (aInside wA)
        omega
      exact ⟨need x y xA yA sep notY notX (fun h=>closes ((G.symm _ _).trans h)) (fun _ h=>beginning _ h),
        need y x yA xA sep.symm notX notY closes (fun _ h=>endpoint _ h)⟩
    let x2 : Fin (p+1) := ⟨2,by omega⟩
    let x1 : Fin (p+1) := ⟨1,by omega⟩
    let x3 : Fin (p+1) := ⟨3,by omega⟩
    have vInside (i : Fin (p+1)) : V i∈A := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have nonadjEnd : row G S y⊆(A.erase y).erase x := by
      intro t h
      have edge := (Finset.mem_filter.mp h).2
      exact Finset.mem_erase.mpr ⟨fun eq=>closes (eq ▸ edge),subset h⟩
    have xFresh : x∈A.erase y := Finset.mem_erase.mpr ⟨sep,xA⟩
    have estimate := Finset.card_le_card nonadjEnd
    rw [Finset.card_erase_of_mem xFresh,Finset.card_erase_of_mem yA,aCount] at estimate
    have exactFour : p=4 := by have h := minimum y yS;omega
    have xeq : V 0=x := P.path.first
    have yeq : V last=y := P.path.last
    have notEnd (i : Fin (p+1)) (lo : 0 < i.val) (hi : i.val < p) : V i≠x ∧ V i≠y := by
      refine ⟨fun h=>?_,fun h=>?_⟩
      · have h := congrArg Fin.val (V.injective (h.trans xeq.symm))
        change i.val=0 at h
        omega
      have h := congrArg Fin.val (V.injective (h.trans yeq.symm))
      change i.val=p at h
      omega
    have h₁ := notEnd x1 (by change 0 < 1;decide) (by change 1 < p;omega)
    have ey1 := (middle (V x1) (vInside x1) h₁.1 h₁.2).2
    have h₂ := notEnd x2 (by change 0 < 2;decide) (by change 2 < p;omega)
    have ex2 := (middle (V x2) (vInside x2) h₂.1 h₂.2).1
    let w : Fin 5→Fin (p+1) := ![0,x1,last,x3,x2]
    have inj : Function.Injective w := by
      intro i j same
      have val := congrArg Fin.val same
      fin_cases i <;> fin_cases j <;> simp [w,x1,x2,x3,last] at val ⊢ <;> omega
    have outer01 : G.adj (V 0) (V x1)=true := P.path.consecutive ⟨0,by omega⟩
    have outer14 : G.adj (V x1) (V last)=true := by rw [yeq,G.symm];exact ey1
    have outer43 : G.adj (V last) (V x3)=true := by
      have hit := P.path.consecutive ⟨3,by omega⟩
      have align : (⟨3,by omega⟩ : Fin p).succ=last := Fin.ext (by change 4=p;omega)
      rw [align] at hit
      exact (G.symm _ _).trans hit
    have outer32 : G.adj (V x3) (V x2)=true := (G.symm _ _).trans (P.path.consecutive ⟨2,by omega⟩)
    have outer20 : G.adj (V x2) (V 0)=true := by rw [xeq,G.symm];exact ex2
    let R : Rim G 5 := ⟨⟨V∘w,V.injective.comp inj⟩,?_⟩
    · have support : Set.range R.vertices=Set.range P.path.vertex := by
        ext z
        constructor
        · rintro ⟨i,rfl⟩
          exact ⟨w i,rfl⟩
        rintro ⟨i,rfl⟩
        have surj : Function.Surjective w := by
          intro i
          have top := i.isLt
          rcases (show i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 by omega) with h|h|h|h|h
          · exact ⟨0,Fin.ext h.symm⟩
          · exact ⟨1,Fin.ext h.symm⟩
          · exact ⟨4,Fin.ext h.symm⟩
          · exact ⟨3,Fin.ext h.symm⟩
          exact ⟨2,Fin.ext (by change p=i.val;omega)⟩
        obtain ⟨j,rfl⟩ := surj i
        exact ⟨j,rfl⟩
      exact ⟨5,by omega,R,support⟩
    intro i j next
    let k := cycleStep i 1
    have eq : k=j := Fin.ext next.symm
    subst j
    change G.adj (V (w i)) (V (w k))=true
    fin_cases i <;> first | exact outer01 | exact outer14 | exact outer43 | exact outer32 | exact outer20
  obtain ⟨k,eq,R,support⟩ := cycle
  subst k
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
    G.edgeCountIn S.toList ≤ 2*S.card := by
  classical
  let claim (T : Finset (Fin n)) := Free G T → G.edgeCountIn T.toList ≤ 2*T.card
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
    have tally := (markedSplit%) G {z} R sep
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
  have tally := (markedSplit%) G A R sep
  rw [cover] at tally
  have zero : directed G A R=0 := by
    unfold directed
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    exact ite_eq_right (closed x hx y hy)
  have cap := C13CliqueNineShortBudget.edges_cap G A
  have numeric : ∀ i : Fin 6,(RamseyC9.edgePairs i.val).length ≤ 2*i.val := by decide +kernel
  have inner : G.edgeCountIn A.toList≤2*A.card := cap.trans (numeric ⟨A.card,by omega⟩)
  omega

#print axioms paid
end Erdos556External.C13CliqueSevenMarkedEdges
