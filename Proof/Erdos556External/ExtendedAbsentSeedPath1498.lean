module
import all Erdos556External.ExtendedFullClasses1498

/-! Private necessary coupled absent-seed support. Christian Hissibini.
The clique ceiling is explicit in this helper; the final colouring-only
root must discharge it by ActualCleanedProfile798.clique_bounds on J.
Paths are recruited with both endpoints outside the FULL actual class.
-/
namespace Erdos556External.ExtendedAbsentSeedPath1498
open Erdos556 DominantBudgetRecruitment ActualFullClasses FanPathReturns ReserveWindow798
set_option autoImplicit false

theorem profile {m : Nat} (lowerM : 1323≤m) (upperM : m≤1498) :
    3≤gap m+5 ∧ gap m+9≤ExtendedCoupledProfiles1498.L m-ActualAbsentSeedPath.cap m-1 ∧
      gap m+11≤ExtendedCoupledProfiles1498.L m-ActualAbsentSeedPath.cap m ∧
      gap m+13≤2*ExtendedCoupledProfiles1498.margin m := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,stock,clique⟩ := (ExtendedCoupledProfiles1498.valid_profile lowerM upperM).2.2.2
  have enough := (Nat.le_max_right (m+1) (gap m+13)).trans stock
  unfold ActualAbsentSeedPath.cap
  exact ⟨by omega,by omega,clique,enough⟩

theorem from_full_class {N m n : Nat} (lowerM : 1323≤m) (upperM : m≤1498)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : CoupledReturnFactory798.Factory frame)
    (sizes : ∀ side,ExtendedCoupledProfiles1498.L m≤(frame.clean side).length)
    (cliqueBounds : ∀ side (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs⊆frame.clean side →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y=c) → xs.length<SourceParityAttachments798.cliqueCeiling m)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (side : Bool) (missingColour wanted : Fin 3) (contactCap : Nat)
    (choice : wanted=red ∨ wanted=green)
    (palette : ∀ x∈frame.clean side,∀ y∈frame.clean side,x≠y →
      colour x y=missingColour ∨ colour x y=wanted)
    (absent : ¬AbsentSeedStructure.Seed colour missingColour
      (lowContacts colour wanted F.W contactCap (frame.clean side)) (frame.clean side))
    (classStock : ExtendedCoupledProfiles1498.margin m≤(lowContacts colour wanted F.W contactCap (frame.clean side)).length)
    (three : 3≤n) (order : n≤gap m+9) :
    ∃ p : OddWindows.Path (fun x y => colour x y=wanted) n,
      (∀ i,p.vertex i∈frame.clean side) ∧
      contactCap+1≤(contacts colour wanted F.W (p.vertex ⟨0,by omega⟩)).length ∧
      contactCap+1≤(contacts colour wanted F.W (p.vertex ⟨n-1,by omega⟩)).length := by
  classical
  let A := lowContacts colour wanted F.W contactCap (frame.clean side)
  have aDistinct : A.Nodup := (frame.eachDistinct side).filter _
  have inside : A⊆frame.clean side := fun x hx =>
    ((mem_lowContacts colour wanted F.W contactCap (frame.clean side) x).mp hx).1
  have cliqueCap : ∀ xs : List (Fin N),xs.Nodup → xs⊆frame.clean side →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y=wanted) → xs.length≤ActualAbsentSeedPath.cap m := by
    intro xs nd subset clique
    have bound := cliqueBounds side xs wanted choice nd subset clique
    change xs.length<(9*m+4)/5+1 at bound
    unfold ActualAbsentSeedPath.cap
    omega
  have lower : ExtendedCoupledProfiles1498.L m≤(frame.clean side).length := sizes side
  have numerical := profile lowerM upperM
  have aStock : ExtendedCoupledProfiles1498.margin m≤A.length := classStock
  obtain ⟨p,insidePath,firstOut,lastOut⟩ := AbsentSeedPath.recruit colour symmetric missingColour wanted A
    (frame.clean side) aDistinct (frame.eachDistinct side) inside palette absent cliqueCap three
    (by omega) (by omega) (by omega)
  exact ⟨p,insidePath,
    outside_full_class colour wanted F.W contactCap (frame.clean side) _ (insidePath _) firstOut,
    outside_full_class colour wanted F.W contactCap (frame.clean side) _ (insidePath _) lastOut⟩


#check from_full_class
#print axioms from_full_class
end Erdos556External.ExtendedAbsentSeedPath1498
