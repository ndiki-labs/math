module
import all Erdos556External.CoupledFullClasses798

/-! Private necessary coupled two-seed support. Christian Hissibini.
Recruit real disjoint six-edge paths after deleting the union of both
seeds (at most eight vertices), using exact finite-window stocks.
No seed or cycle conclusion is claimed by this support alone.
-/
namespace Erdos556External.CoupledSixPathRecruitment798
open Erdos556 DominantBudgetRecruitment ActualFullClasses FanPathReturns
open DistinctRepresentatives ReserveWindow798 DisjointSixPaths
open TailSixPathRecruitment
set_option autoImplicit false

theorem recruit {N m : Nat} (lowerM : 798≤m) (upperM : m≤1322)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : CoupledReturnFactory798.Factory frame) (first : CoupledFirstWindow798.FirstData F)
    (windows : CoupledWindowIterations798.Data first)
    (banned : List (Fin N)) (banSize : banned.length≤8) :
    ∃ c,(c=first.other ∨ c=F.chosen) ∧
      ∃ selected : List (Packet colour (part colour first.other F.W frame.clean)
        first.other F.chosen (preferred first.other)),
        selected.length=CoupledWindowProfiles798.number m ∧ (selected.map Packet.vertices).flatten.Nodup ∧
        (∀ p∈selected,p.shade=c) ∧
        ∀ p∈selected,∀ x∈p.vertices,x∉banned ∧
          ∃ side,x∈lowContacts colour first.other F.W 2 (frame.clean side) ∨
            x∈lowContacts colour F.chosen F.W 3 (frame.clean side) := by
  classical
  obtain ⟨stocks,_,_,classApart⟩ := CoupledFullClasses798.from_iterations lowerM upperM colour red green blue sides exterior frame F first windows
  obtain ⟨_,_,_,_,_,_,positive,stock,_,_,_,_⟩ := windows.exactProfile
  have numerical : 0<CoupledWindowProfiles798.number m ∧
      4*CoupledWindowProfiles798.number m+17≤CoupledWindowProfiles798.margin m := ⟨positive,stock⟩
  let Fs := fun side => lowContacts colour first.other F.W 2 (frame.clean side)
  let Us := fun side => lowContacts colour F.chosen F.W 3 (frame.clean side)
  let left := fun side => available (Fs side) banned
  let right := fun side => available (Us side) banned
  have fData : ∀ side,∀ x∈Fs side,x∈frame.clean side := by
    intro side x hx
    exact ((mem_lowContacts colour first.other F.W 2 (frame.clean side) x).mp hx).1
  have uData : ∀ side,∀ x∈Us side,x∈frame.clean side := by
    intro side x hx
    exact ((mem_lowContacts colour F.chosen F.W 3 (frame.clean side) x).mp hx).1
  have fND : ∀ side,(Fs side).Nodup := fun side => (frame.eachDistinct side).filter _
  have uND : ∀ side,(Us side).Nodup := fun side => (frame.eachDistinct side).filter _
  have lData : ∀ side,∀ x∈left side,x∈Fs side ∧ x∉banned := by
    intro side x hx;exact (mem_available x (Fs side) banned).mp hx
  have rData : ∀ side,∀ x∈right side,x∈Us side ∧ x∉banned := by
    intro side x hx;exact (mem_available x (Us side) banned).mp hx
  have allDistinct : ∀ side,(left side++right side).Nodup := by
    intro side
    exact List.nodup_append.mpr ⟨(fND side).filter _,(uND side).filter _,
      fun x hx y hy => classApart side side x (lData side x hx).1 y (rData side y hy).1⟩
  have cleanInside : ∀ side,∀ x∈left side++right side,x∈frame.clean side := by
    intro side x hx
    rcases List.mem_append.mp hx with hf|hu
    · exact fData side x (lData side x hf).1
    · exact uData side x (rData side x hu).1
  have apart : ∀ x∈left false++right false,∀ y∈left true++right true,x≠y := by
    intro x hx y hy
    exact (List.nodup_append.mp frame.distinct).2.2 x (cleanInside false x hx) y (cleanInside true y hy)
  have leftPart : ∀ side,∀ x∈left side,part colour first.other F.W frame.clean x=true := by
    intro side x hx
    have member := (lData side x hx).1
    have full : x∈Fs false++Fs true := by cases side <;> simp_all
    simpa [part,Fs] using full
  have rightPart : ∀ side,∀ x∈right side,part colour first.other F.W frame.clean x=false := by
    intro side x hx
    have uMem := (rData side x hx).1
    have absent : x∉Fs false++Fs true := by
      intro member
      rcases List.mem_append.mp member with inFalse|inTrue
      · exact classApart false side x inFalse x uMem rfl
      · exact classApart true side x inTrue x uMem rfl
    simpa [part,Fs] using absent
  have switched (x y : Fin N) (edge : colour x y=red ∨ colour x y=green) :
      colour x y=first.other ∨ colour x y=F.chosen := by
    rcases first.choice with ⟨chosen,other⟩|⟨chosen,other⟩
    · simpa [chosen,other] using edge.symm
    · simpa [chosen,other] using edge
  have coloursDifferent : first.other≠F.chosen := by
    rcases first.choice with ⟨chosen,other⟩|⟨chosen,other⟩
    · simpa [chosen,other] using Ne.symm different
    · simpa [chosen,other] using different
  have palette : ∀ side,∀ x∈left side,∀ y∈right side,
      colour x y=first.other ∨ colour x y=F.chosen := by
    intro side x hx y hy
    have ne := classApart side side x (lData side x hx).1 y (rData side y hy).1
    exact switched x y (frame.internalPalette side x (fData side x (lData side x hx).1)
      y (uData side y (rData side y hy).1) ne)
  have lEnough : ∀ side,4*CoupledWindowProfiles798.number m+9≤(left side).length := by
    intro side
    have stock := (stocks side).1
    have loss := available_budget (Fs side) banned (fND side)
    change (Fs side).length≤(left side).length+banned.length at loss
    change CoupledWindowProfiles798.margin m≤(Fs side).length at stock
    omega
  have rEnough : ∀ side,4*CoupledWindowProfiles798.number m+9≤(right side).length := by
    intro side
    have stock := (stocks side).2
    have loss := available_budget (Us side) banned (uND side)
    change (Us side).length≤(right side).length+banned.length at loss
    change CoupledWindowProfiles798.margin m≤(Us side).length at stock
    omega
  obtain ⟨c,choice,selected,count,nd,same,inside⟩ := TwoSideSixPaths.recruit colour symmetric
    (part colour first.other F.W frame.clean) first.other F.chosen coloursDifferent (preferred first.other)
    (CoupledWindowProfiles798.number m) numerical.1 left right allDistinct apart leftPart rightPart palette lEnough rEnough
  refine ⟨c,choice,selected,count,nd,same,?_⟩
  intro p hp x hx
  have member := inside p hp hx
  rcases List.mem_append.mp member with before|inUTrue
  · rcases List.mem_append.mp before with inFalse|inFTrue
    · rcases List.mem_append.mp inFalse with inFFalse|inUFalse
      · exact ⟨(lData false x inFFalse).2,false,Or.inl (lData false x inFFalse).1⟩
      · exact ⟨(rData false x inUFalse).2,false,Or.inr (rData false x inUFalse).1⟩
    · exact ⟨(lData true x inFTrue).2,true,Or.inl (lData true x inFTrue).1⟩
  · exact ⟨(rData true x inUTrue).2,true,Or.inr (rData true x inUTrue).1⟩


#check recruit
#print axioms recruit
end Erdos556External.CoupledSixPathRecruitment798
