module
import Mathlib.Data.Finset.Basic
public meta import Lean.PrivateName
import all C13ExteriorFourPathBound

/-! Christian Hissibini, private. A graph with more than three edges
per vertex contains a path of length five. A four-edge path at
minimum degree four either extends or its five vertices separate. -/
namespace Erdos556External.C13ExteriorFivePathBound

open RamseyC12 C13PathsOnDisjointSets
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

macro "extendFive%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order43ExteriorLedger name.getId))

theorem exists_path {n : Nat} (G : Graph n) (S : Finset (Fin n))
    (dense : 3*S.card<G.edgeCountIn S.toList) :
    ∃ x y : Fin n,Nonempty (On (relation G) 5 x y (↑S : Set (Fin n))) := by
  classical
  let claim (W : Finset (Fin n)) := 3*W.card<G.edgeCountIn W.toList →
    ∃ x y : Fin n,Nonempty (On (relation G) 5 x y (↑W : Set (Fin n)))
  suffices claim S from this dense
  refine Finset.strongInductionOn (p:=claim) S ?_
  intro W order many
  change 3*W.card<G.edgeCountIn W.toList at many
  have extend (D : Finset (Fin n)) (sub : D⊆W) {x y : Fin n}
      (P : On (relation G) 5 x y (↑D : Set (Fin n))) :
      Nonempty (On (relation G) 5 x y (↑W : Set (Fin n))) :=
    ⟨⟨P.path,fun i=>sub (P.contained i)⟩⟩
  by_cases low : ∃ v∈W,(row G W v).card≤3
  · obtain ⟨v,hv,deg⟩ := low
    let D := W.erase v
    have apart : Disjoint ({v} : Finset (Fin n)) D := Finset.disjoint_left.mpr (by
      intro z hz hd
      obtain rfl := Finset.mem_singleton.mp hz
      exact Finset.notMem_erase _ _ hd)
    have cover : ({v} : Finset (Fin n))∪D=W := by rw [Finset.singleton_union];exact Finset.insert_erase hv
    have paid := (liveEdgeSplit%) G {v} D apart
    rw [cover,directed_rows,Finset.sum_singleton] at paid
    have empty : G.edgeCountIn ({v} : Finset (Fin n)).toList=0 := by simp [Graph.edgeCountIn,Graph.degreeIn]
    rw [empty,Nat.zero_add] at paid
    have w := Finset.card_erase_add_one hv
    change D.card+1=W.card at w
    have one := Finset.card_le_card (Finset.filter_subset_filter
      (fun x=>G.adj v x=true) (Finset.erase_subset v W))
    change (row G D v).card≤(row G W v).card at one
    obtain ⟨x,y,⟨P⟩⟩ := order D (Finset.erase_ssubset hv) (by omega)
    exact ⟨x,y,extend D (Finset.erase_subset v W) P⟩
  push Not at low
  by_contra! absent
  obtain ⟨x,y,⟨P⟩⟩ := (extendFive% Erdos556External.C13Order43ExteriorLedger.path_four) G W many
  let C := Finset.univ.image P.path.vertex
  have cSub : C⊆W := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact P.contained i
  have cSize : C.card=5 := by
    unfold C
    rw [Finset.card_image_of_injective _ P.path.injective,Finset.card_univ,Fintype.card_fin]
  have yIn : y∈C := Finset.mem_image.mpr ⟨Fin.last 4,Finset.mem_univ _,P.path.last⟩
  have xIn : x∈C := Finset.mem_image.mpr ⟨0,Finset.mem_univ _,P.path.first⟩
  have different : x≠y := fun eq=>by
    have h := P.path.injective (P.path.first.trans (eq.trans P.path.last.symm))
    exact (by decide : (0 : Fin 5)≠Fin.last 4) h
  have lastRow : row G W y⊆C.erase y := by
    intro z hz
    obtain ⟨zW,yz⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_erase.mpr ⟨fun eq=>(relation G).loopless y (eq ▸ yz),?_⟩
    by_contra outside
    have fresh (i : Fin 5) : P.path.vertex i≠z :=
      fun eq=>outside (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩)
    exact (absent x z).false ((extendFive% Erdos556External.C13Order43ExteriorLedger.onSet) W P fresh zW yz)
  have yDeg := low y (tail_mem P)
  have cErased : (C.erase y).card=4 := by rw [Finset.card_erase_of_mem yIn,cSize]
  have same : row G W y=C.erase y := Finset.eq_of_subset_of_card_le lastRow (by omega)
  have xRow : x∈row G W y := same.symm ▸ Finset.mem_erase.mpr ⟨different,xIn⟩
  have yx : (relation G).Adj y x := (Finset.mem_filter.mp xRow).2
  have circular (i : Fin 5) :
      (relation G).Adj (P.path.vertex i) (P.path.vertex (RamseyC9.cycleStep i 1)) := by
    by_cases last : i=Fin.last 4
    · subst i
      have first : P.path.vertex 0=x := P.path.first
      rw [show RamseyC9.cycleStep (Fin.last 4) 1=0 by decide,P.path.last,first]
      exact yx
    have neq : i.val≠4 := fun h=>last (Fin.ext h)
    let j : Fin 4 := ⟨i.val,by have := i.isLt;omega⟩
    have cast : j.castSucc=i := Fin.ext rfl
    have step : j.succ=RamseyC9.cycleStep i 1 := by
      rw [←cast]
      exact (by decide +kernel : ∀ j : Fin 4,j.succ=RamseyC9.cycleStep j.castSucc 1) j
    rw [←step,←cast]
    exact P.path.consecutive j
  have zeroCross (u : Fin n) (hu : u∈C) (v : Fin n) (hv : v∈W\C) :
      ¬(relation G).Adj u v := by
    intro uv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    have permutes (i : Fin 5) : Function.Injective (fun j : Fin 5=>RamseyC9.cycleStep i j.val) :=
      (by decide +kernel : ∀ i : Fin 5,∀ j k : Fin 5,
        RamseyC9.cycleStep i j.val=RamseyC9.cycleStep i k.val→j=k) i
    let f (j : Fin 5) := P.path.vertex (RamseyC9.cycleStep i ((j.val+1)%5))
    have shift : ∀ j k : Fin 5,(j.val+1)%5=(k.val+1)%5→j=k := by decide +kernel
    have injective : Function.Injective f := by
      intro j k same
      apply shift j k
      have eq : (fun j : Fin 5=>RamseyC9.cycleStep i j.val) ⟨(j.val+1)%5,by omega⟩=
          (fun j : Fin 5=>RamseyC9.cycleStep i j.val) ⟨(k.val+1)%5,by omega⟩ := P.path.injective same
      exact congrArg Fin.val (permutes i eq)
    have last : f (Fin.last 4)=P.path.vertex i := by
      exact congrArg P.path.vertex ((by decide +kernel : ∀ i : Fin 5,RamseyC9.cycleStep i 0=i) i)
    have step (j : Fin 4) : (relation G).Adj (f j.castSucc) (f j.succ) := by
      have eq : RamseyC9.cycleStep (RamseyC9.cycleStep i ((j.castSucc.val+1)%5)) 1=
          RamseyC9.cycleStep i ((j.succ.val+1)%5) := by
        exact (by decide +kernel : ∀ i : Fin 5,∀ j : Fin 4,
          RamseyC9.cycleStep (RamseyC9.cycleStep i ((j.castSucc.val+1)%5)) 1=
            RamseyC9.cycleStep i ((j.succ.val+1)%5)) i j
      simpa only [f,eq] using circular (RamseyC9.cycleStep i ((j.castSucc.val+1)%5))
    let Q : On (relation G) 4 (f 0) (P.path.vertex i) (↑W : Set (Fin n)) :=
      ⟨⟨f,injective,rfl,last,step⟩,fun j=>P.contained _⟩
    obtain ⟨vW,vNot⟩ := Finset.mem_sdiff.mp hv
    have fresh (j : Fin 5) : Q.path.vertex j≠v :=
      fun eq=>vNot (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,eq⟩)
    exact (absent _ v).false ((extendFive% Erdos556External.C13Order43ExteriorLedger.onSet) W Q fresh vW uv)
  let R := W\C
  have apart : Disjoint C R := Finset.disjoint_left.mpr (fun _ hc hr=>(Finset.mem_sdiff.mp hr).2 hc)
  have cover : C∪R=W := Finset.union_sdiff_of_subset cSub
  have cross : directed G C R=0 := by
    rw [directed_rows]
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨vR,uv⟩ := Finset.mem_filter.mp hv
    exact zeroCross u hu v vR uv
  have cap := C13CliqueNineShortBudget.edges_cap G C
  rw [cSize] at cap
  change G.edgeCountIn C.toList≤10 at cap
  have total := (liveEdgeSplit%) G C R apart
  rw [cover,cross,Nat.add_zero] at total
  have sizes := Finset.card_union_of_disjoint apart
  rw [cover,cSize] at sizes
  have subset : R⊂W := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun eq=>by rw [eq] at sizes;omega⟩
  obtain ⟨a,b,⟨Q⟩⟩ := order R subset (by omega)
  exact (absent a b).false (extend R Finset.sdiff_subset Q).some

#print axioms exists_path
end Erdos556External.C13ExteriorFivePathBound
