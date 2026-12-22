module
import all Erdos556External.CoupledFullClasses291

/-! Private R70 actual absent-seed path, Christian Hissibini. r85: use
both dimensions of the full classes and the actual clique ceiling. The
path is recruited with BOTH endpoints outside the full forbidden class.
Clique cap and stocks are explicit in this shared consumer; the actual
caller must discharge them from its recruited spine and four rounds.
-/
namespace Erdos556External.CoupledAbsentPath291
open Erdos556 FanPathReturns ActualFullClasses CoupledWindowRounds291
open CoupledRecruitmentProfiles291 (g)
set_option autoImplicit false

theorem recruit {N m p n cap contactCap : Nat} {colour : EdgeColouring N} {wanted other : Fin 3}
    {W : Fin (g m p) → Fin N} {supports : Bool → List (Fin N)}
    (C : Context m p colour wanted other W supports) (side : Bool)
    (cliqueCap : ∀ xs : List (Fin N),xs.Nodup → xs⊆supports side →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y=wanted) → xs.length≤cap)
    (absent : ¬AbsentSeedStructure.Seed colour other
      (lowContacts colour wanted W contactCap (supports side)) (supports side))
    (stock : CoupledReturnProfiles291.margin m p side≤
      (lowContacts colour wanted W contactCap (supports side)).length)
    (three : 3≤n) (pathRoom : n≤CoupledReturnProfiles291.sideOrder m p side-cap-1)
    (totalRoom : n+2≤CoupledReturnProfiles291.sideOrder m p side-cap)
    (twice : n+4≤2*CoupledReturnProfiles291.margin m p side) :
    ∃ path : OddWindows.Path (fun x y=>colour x y=wanted) n,
      (∀ i,path.vertex i∈supports side) ∧
      contactCap+1≤(contacts colour wanted W (path.vertex ⟨0,by omega⟩)).length ∧
      contactCap+1≤(contacts colour wanted W (path.vertex ⟨n-1,by omega⟩)).length := by
  classical
  let A:=lowContacts colour wanted W contactCap (supports side)
  have hostDistinct : (supports side).Nodup := by
    cases side
    · exact (List.nodup_append.mp C.distinct).1
    · exact (List.nodup_append.mp C.distinct).2.1
  have aDistinct : A.Nodup:=hostDistinct.filter _
  have inside : A⊆supports side:=fun x hx=>((mem_lowContacts colour wanted W contactCap (supports side) x).mp hx).1
  obtain ⟨path,pathInside,firstOut,lastOut⟩:=AbsentSeedPath.recruit colour C.symmetric other wanted A
    (supports side) aDistinct hostDistinct inside
    (fun x hx y hy ne=>(C.insidePalette side x hx y hy ne).symm) absent cliqueCap three
    (by have :=C.lower side;omega) (by have :=C.lower side;omega)
    (by
      have classLower : CoupledReturnProfiles291.margin m p side≤A.length:=stock
      omega)
  exact ⟨path,pathInside,
    outside_full_class colour wanted W contactCap (supports side) _ (pathInside _) firstOut,
    outside_full_class colour wanted W contactCap (supports side) _ (pathInside _) lastOut⟩

#check Erdos556External.AbsentSeedPath.recruit
#print axioms Erdos556External.AbsentSeedPath.recruit
#print axioms recruit
end Erdos556External.CoupledAbsentPath291
