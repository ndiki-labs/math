module
import all Erdos556External.CoupledAbsentPath291
import all Erdos556External.WeightedFanReturn

/-! Private R70 absent-seed consumers, Christian Hissibini. r85 uniform
closure, final absent-seed paragraph: exact gap+9 / gap+5 vertex paths,
both endpoints outside the FULL class, and actual opposite-side anchors.
The weighted branch forces four initial B anchors, without B/U disjointness.
Clique caps, four-round families and initial B must be recruited upstream.
-/
namespace Erdos556External.CoupledAbsentReturn291
open Erdos556 FanPathReturns ActualFullClasses CoupledWindowRounds291 CoupledFirstWindow291
open CoupledRecruitmentProfiles291 (g)
set_option autoImplicit false

theorem wanted_cycle_from_no_other_seed {N m p : Nat} {colour : EdgeColouring N} {wanted other : Fin 3}
    {W : Fin (g m p) → Fin N} {supports : Bool → List (Fin N)}
    (C : Context m p colour wanted other W supports) (different : wanted≠other)
    (eight : 8≤g m p) (rounds : StageFamilies colour wanted other W supports 3)
    (guards : CoupledReturnProfiles291.PacketGuard m p)
    (cliqueCap : ∀ xs : List (Fin N),xs.Nodup → xs⊆supports false →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y=wanted) → xs.length≤(9*m+4)/5)
    (absent : ¬AbsentSeedStructure.Seed colour other
      (lowContacts colour wanted W 3 (supports false)) (supports false)) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  let D:=CoupledReturnProfiles291.gap m p
  have balance : D+2*g m p=2*m+1:=by dsimp [D,CoupledReturnProfiles291.gap];have :=C.cap;omega
  obtain ⟨stocks,_,_,_⟩:=CoupledFullClasses291.from_rounds C different (by omega) rounds
  have hostRoom : D+11≤CoupledReturnProfiles291.sideOrder m p false-(9*m+4)/5:=guards.2.2.2.2.1
  have twice : D+13≤2*CoupledReturnProfiles291.margin m p false := by
    have bound:=guards.2.2.2.1
    have small:=Nat.min_le_left (CoupledReturnProfiles291.margin m p false) (CoupledReturnProfiles291.margin m p true)
    omega
  obtain ⟨path,inside,left,right⟩:=CoupledAbsentPath291.recruit C false cliqueCap absent (stocks false).2
    (n:=D+9) (by omega) (by omega) (by omega) (by omega)
  have enough : g m p-5≤(CoupledReturnProfiles291.stage m p 3).1 true:=(guards.2.1 true).1
  let A:=fun i : Fin ((g m p-6)+1)=>rounds.red.labels true ⟨i.val,by have :=i.isLt;omega⟩
  have ai : Function.Injective A := by
    intro i j same
    have equal:=(rounds.red.injective true) same
    have values:=congrArg (fun z : Fin ((CoupledReturnProfiles291.stage m p 3).1 true)=>z.val) equal
    exact Fin.ext values
  have aInside : ∀ i,A i∈supports true:=fun i=>rounds.red.inside true _
  have pa : ∀ i j,path.vertex i≠A j:=fun i j=>(List.nodup_append.mp C.distinct).2.2 _ (inside i) _ (aInside j)
  have wa : ∀ i j,W i≠A j:=fun i j=>Ne.symm (C.outside true _ (aInside j) i)
  have pw : ∀ i j,path.vertex i≠W j:=fun i j=>C.outside false _ (inside i) j
  have defects : ∀ i,(missing colour wanted W (A i)).length≤2:=fun i=>rounds.red.defects true _
  have right' : 4≤(contacts colour wanted W (path.vertex ⟨D+8,by omega⟩)).length := by
    have equal : (⟨D+8,by omega⟩ : Fin (D+9))=⟨D+9-1,by omega⟩:=Fin.ext (by change D+8=D+9-1;omega)
    rw [equal]
    exact right
  exact cycle_from_fan_bounds (D:=D+8) (t:=g m p-6) (h:=2)
    colour C.symmetric wanted path W A C.wi ai wa pw pa defects left right' (by omega) (by omega)

theorem other_cycle_from_no_wanted_seed {N m p : Nat} {colour : EdgeColouring N} {wanted other : Fin 3}
    {W : Fin (g m p) → Fin N} {supports : Bool → List (Fin N)}
    (C : Context m p colour wanted other W supports) (different : wanted≠other)
    (eight : 8≤g m p) (rounds : StageFamilies colour wanted other W supports 3)
    (base : Family colour other W supports (CoupledReturnProfiles291.initial m p) 1)
    (four : ∀ side,4≤CoupledReturnProfiles291.initial m p side)
    (guards : CoupledReturnProfiles291.PacketGuard m p)
    (cliqueCap : ∀ xs : List (Fin N),xs.Nodup → xs⊆supports false →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y=other) → xs.length≤(9*m+4)/5)
    (absent : ¬AbsentSeedStructure.Seed colour wanted
      (lowContacts colour other W 2 (supports false)) (supports false)) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  let D:=CoupledReturnProfiles291.gap m p
  have balance : D+2*g m p=2*m+1:=by dsimp [D,CoupledReturnProfiles291.gap];have :=C.cap;omega
  obtain ⟨stocks,_,_,_⟩:=CoupledFullClasses291.from_rounds C different (by omega) rounds
  have hostRoom : D+11≤CoupledReturnProfiles291.sideOrder m p false-(9*m+4)/5:=guards.2.2.2.2.1
  have twice : D+13≤2*CoupledReturnProfiles291.margin m p false := by
    have bound:=guards.2.2.2.1
    have small:=Nat.min_le_left (CoupledReturnProfiles291.margin m p false) (CoupledReturnProfiles291.margin m p true)
    omega
  obtain ⟨path,inside,left,right⟩:=CoupledAbsentPath291.recruit C.swap false cliqueCap absent (stocks false).1
    (n:=D+5) (by omega) (by omega) (by omega) (by omega)
  have enough : ∀ side,g m p-3≤(CoupledReturnProfiles291.stage m p 3).2 side:=fun side=>(guards.2.1 side).2.1
  obtain ⟨nearby,_,nearSize,_,A,ai,aSides,aClass,special⟩:=CoupledVariableWindows291.reserve_four_B
    (CoupledReturnProfiles291.initial m p) (CoupledReturnProfiles291.stage m p 3).2 false
    (r:=(g m p-8)+5) (by omega) four (by have :=enough true;omega)
    supports C.distinct base.labels rounds.green.labels base.injective rounds.green.injective
    base.inside rounds.green.inside
  have noLocal : nearby=[] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [Bool.not_false] at nearSize
    have :=enough true
    omega
  have aInside : ∀ i,A i∈supports true := by
    intro i
    rcases aSides i with opposite|nearMember
    · exact opposite
    · exact False.elim (by simpa only [noLocal,List.not_mem_nil] using nearMember)
  have defects : ∀ i,(missing colour other W (A i)).length≤3 := by
    intro i
    rcases aClass i with ⟨j,equal⟩|⟨side,j,equal⟩
    · rw [equal]
      have bound:=base.defects (!false) j
      omega
    · rw [equal]
      exact rounds.green.defects side j
  have precise : ∀ i,i.val≤2 ∨ i.val=(g m p-8)+4 → (missing colour other W (A i)).length≤1 := by
    intro i hi
    obtain ⟨j,equal⟩:=special i (by omega)
    rw [equal]
    exact base.defects true j
  have pa : ∀ i j,path.vertex i≠A j:=fun i j=>(List.nodup_append.mp C.distinct).2.2 _ (inside i) _ (aInside j)
  have wa : ∀ i j,W i≠A j:=fun i j=>Ne.symm (C.outside true _ (aInside j) i)
  have pw : ∀ i j,path.vertex i≠W j:=fun i j=>C.outside false _ (inside i) j
  have right' : 3≤(contacts colour other W (path.vertex ⟨D+4,by omega⟩)).length := by
    have equal : (⟨D+4,by omega⟩ : Fin (D+5))=⟨D+5-1,by omega⟩:=Fin.ext (by change D+4=D+5-1;omega)
    rw [equal]
    exact right
  exact WeightedFanReturn.cycle_from_weighted_fans (D:=D+4) (n:=g m p-8)
    colour C.symmetric other path W A C.wi ai wa pw pa defects precise left right' (by omega) (by omega)

#print axioms wanted_cycle_from_no_other_seed
#print axioms other_cycle_from_no_wanted_seed
end Erdos556External.CoupledAbsentReturn291
