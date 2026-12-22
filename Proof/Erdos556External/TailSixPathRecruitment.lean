module
import all Erdos556External.ActualFullClasses
import all Erdos556External.TwoSideSixPaths

/-! Private #556, Christian Hissibini. r85 uniform-tail two-seed branch:
after banning at most eight actual seed vertices, recruit q actual
disjoint six-edge paths of one colour on the SAME cleaned sides/J.
This does not yet truncate paths, add the seed/singletons, or close J. -/
namespace Erdos556External.TailSixPathRecruitment
open Erdos556 DominantBudgetRecruitment ActualTailReturnFactory ActualTailFirstWindow
open ActualTailFourWindows ActualFullClasses FanPathReturns DistinctRepresentatives
open ReserveWindow798 DisjointSixPaths
set_option autoImplicit false

def number (m : Nat) := (marginOrder m-17)/4

noncomputable def part {N g : Nat} (colour : EdgeColouring N) (red : Fin 3)
    (W : Fin g → Fin N) (clean : Bool → List (Fin N)) (x : Fin N) : Bool := by
  classical
  exact decide (x∈lowContacts colour red W 2 (clean false)++lowContacts colour red W 2 (clean true))

def preferred (red c : Fin 3) : Bool := decide (c≠red)

theorem profile {m : Nat} (tail : 1499≤m) (margin : 3*m≤5*marginOrder m+5) :
    0<number m ∧ 4*number m+17≤marginOrder m ∧
      gap m+11≤6*number m ∧ (gap m+16)/6+1≤witnessOrder m-6 ∧
      m+1≤2*marginOrder m ∧ number m=(marginOrder m-20+3)/4 := by
  unfold number gap witnessOrder
  omega

theorem recruit {N m : Nat} (tail : 1499≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : Factory frame) (first : FirstWindowData F) (four : FourWindowData first)
    (banned : List (Fin N)) (banSize : banned.length≤8) :
    ∃ c,(c=first.other ∨ c=F.chosen) ∧
      ∃ selected : List (Packet colour (part colour first.other F.W frame.clean)
        first.other F.chosen (preferred first.other)),
        selected.length=number m ∧ (selected.map Packet.vertices).flatten.Nodup ∧
        (∀ p∈selected,p.shade=c) ∧
        ∀ p∈selected,∀ x∈p.vertices,x∉banned ∧
          ∃ side,x∈lowContacts colour first.other F.W 2 (frame.clean side) ∨
            x∈lowContacts colour F.chosen F.W 3 (frame.clean side) := by
  classical
  obtain ⟨stocks,_,_,classApart⟩ := ActualFullClasses.from_four_windows tail colour red green blue sides exterior frame F first four
  have numerical := profile tail four.marginLower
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
  have lEnough : ∀ side,4*number m+9≤(left side).length := by
    intro side
    have stock := (stocks side).1
    have loss := available_budget (Fs side) banned (fND side)
    change (Fs side).length≤(left side).length+banned.length at loss
    change marginOrder m≤(Fs side).length at stock
    omega
  have rEnough : ∀ side,4*number m+9≤(right side).length := by
    intro side
    have stock := (stocks side).2
    have loss := available_budget (Us side) banned (uND side)
    change (Us side).length≤(right side).length+banned.length at loss
    change marginOrder m≤(Us side).length at stock
    omega
  obtain ⟨c,choice,selected,count,nd,same,inside⟩ := TwoSideSixPaths.recruit colour symmetric
    (part colour first.other F.W frame.clean) first.other F.chosen coloursDifferent (preferred first.other)
    (number m) numerical.1 left right allDistinct apart leftPart rightPart palette lEnough rEnough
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

#print axioms Erdos556External.TailSixPathRecruitment.recruit
end Erdos556External.TailSixPathRecruitment
