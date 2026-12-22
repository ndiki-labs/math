module
import all Erdos556External.PathRouting

/-! Private physical route constructor, Christian Hissibini.
The two routes are witnesses here; the composite graph theorem must
recruit them through the indexed two-set theorem. Not a progress unit. -/
namespace Erdos556External.CompatibleExteriorRoute
open Erdos556.OddWindows
open Erdos556External.PathExtension
open Erdos556External.PathRouting
universe u
set_option autoImplicit false

private theorem tail_outside {V:Type u} {edge:V → V → Prop} {p l:Nat}
    (P:Path edge (p+1)) (R:Path edge (l+1)) (positive:1 ≤ l) (a:Fin (p+1))
    (start:R.vertex ⟨0,by omega⟩=P.vertex a)
    (clean:∀t s,R.vertex t=P.vertex s → R.vertex t=P.vertex a):
    ∀k t,P.vertex k≠(PathRouting.tail R positive).vertex t := by
  intro k t same
  have actual:R.vertex ⟨t.val+1,by have:=t.isLt;omega⟩=P.vertex k:=same.symm
  have anchored:=clean _ k actual
  have indices:=congrArg Fin.val (R.injective (anchored.trans start.symm))
  change t.val+1=0 at indices
  omega

/-- Construct the REAL exterior route from two terminal-clean, disjoint
routes and an actual segment of Q. Route lengths one, hence tails of
length zero, are retained. Both physical attachments are produced. -/
theorem from_two_routes {V:Type u} {edge:V → V → Prop} {p q l r:Nat}
    (symm:∀x y,edge x y → edge y x)
    (P:Path edge (p+1)) (Q:Path edge (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (i j:Fin (p+1)) (x y:Fin (q+1))
    (RA:Path edge (l+1)) (RB:Path edge (r+1))
    (firstA:RA.vertex ⟨0,by omega⟩=P.vertex i) (lastA:RA.vertex ⟨l,by omega⟩=Q.vertex x)
    (firstB:RB.vertex ⟨0,by omega⟩=P.vertex j) (lastB:RB.vertex ⟨r,by omega⟩=Q.vertex y)
    (cleanPA:∀t s,RA.vertex t=P.vertex s → RA.vertex t=P.vertex i)
    (cleanPB:∀t s,RB.vertex t=P.vertex s → RB.vertex t=P.vertex j)
    (cleanQA:∀t s,RA.vertex t=Q.vertex s → RA.vertex t=Q.vertex x)
    (cleanQB:∀t s,RB.vertex t=Q.vertex s → RB.vertex t=Q.vertex y)
    (disjoint:∀s t,RA.vertex s≠RB.vertex t)
    (far:x.val+3 ≤ y.val ∨ y.val+3 ≤ x.val):
    ∃n:Nat,3 ≤ n ∧ ∃R:Path edge (n+1),
      (∀a b,P.vertex a≠R.vertex b) ∧
      edge (P.vertex i) (R.vertex ⟨0,by omega⟩) ∧
      edge (R.vertex ⟨n,by omega⟩) (P.vertex j) := by
  have posA:1 ≤ l := by
    by_contra small
    have zero:l=0:=by omega
    subst l
    exact apart i x (firstA.symm.trans lastA)
  have posB:1 ≤ r := by
    by_contra small
    have zero:r=0:=by omega
    subst r
    exact apart j y (firstB.symm.trans lastB)
  obtain ⟨s,long,S,sFirst,sLast,sSupport⟩:=PathRouting.between symm Q x y far
  let TA:=PathRouting.tail RA posA
  let TB:=PathRouting.tail RB posB
  let U:=reversed symm TB
  have aEnd:TA.vertex ⟨l-1,by omega⟩=Q.vertex x:=(tail_last RA posA).trans lastA
  have uFirst:U.vertex ⟨0,by omega⟩=Q.vertex y := by
    change TB.vertex ⟨r-1-0,by omega⟩=Q.vertex y
    simpa only [Nat.sub_zero] using (tail_last RB posB).trans lastB
  have uLast:U.vertex ⟨r-1,by omega⟩=RB.vertex ⟨1,by omega⟩ := by
    change RB.vertex ⟨r-1-(r-1)+1,by omega⟩=RB.vertex ⟨1,by omega⟩
    apply congrArg RB.vertex
    apply Fin.ext
    change r-1-(r-1)+1=1
    omega
  have aMeet:∀t u,TA.vertex t=S.vertex u → t.val=l-1 ∧ u.val=0 := by
    intro t u same
    obtain ⟨z,member⟩:=sSupport u
    have onQ:RA.vertex ⟨t.val+1,by have:=t.isLt;omega⟩=Q.vertex z:=same.trans member
    have anchor:TA.vertex t=Q.vertex x:=cleanQA _ z onQ
    have left:=congrArg Fin.val (TA.injective (anchor.trans aEnd.symm))
    have right:=congrArg Fin.val (S.injective (same.symm.trans (anchor.trans sFirst.symm)))
    change t.val=l-1 at left
    change u.val=0 at right
    exact ⟨left,right⟩
  have aShared:TA.vertex ⟨l-1,by omega⟩=S.vertex ⟨0,by omega⟩:=aEnd.trans sFirst.symm
  let J:=PathRouting.join TA S aShared aMeet
  have jLast:J.vertex ⟨l-1+s,by omega⟩=Q.vertex y:=(join_last TA S aShared aMeet).trans sLast
  have bMeet:∀t u,J.vertex t=U.vertex u → t.val=l-1+s ∧ u.val=0 := by
    intro t u same
    rcases join_support TA S aShared aMeet t with ⟨v,member⟩|⟨v,member⟩
    · have collision:RA.vertex ⟨v.val+1,by have:=v.isLt;omega⟩=RB.vertex ⟨r-1-u.val+1,by have:=u.isLt;omega⟩:=member.symm.trans same
      exact False.elim (disjoint _ _ collision)
    · obtain ⟨z,onQ⟩:=sSupport v
      have actual:RB.vertex ⟨r-1-u.val+1,by have:=u.isLt;omega⟩=Q.vertex z:=same.symm.trans (member.trans onQ)
      have anchor:U.vertex u=Q.vertex y:=cleanQB _ z actual
      have left:=congrArg Fin.val (J.injective ((same.trans anchor).trans jLast.symm))
      have right:=congrArg Fin.val (U.injective (anchor.trans uFirst.symm))
      change t.val=l-1+s at left
      change u.val=0 at right
      exact ⟨left,right⟩
  have bShared:J.vertex ⟨l-1+s,by omega⟩=U.vertex ⟨0,by omega⟩:=jLast.trans uFirst.symm
  let K:=PathRouting.join J U bShared bMeet
  have kFirst:K.vertex ⟨0,by omega⟩=RA.vertex ⟨1,by omega⟩:=
    (join_first J U bShared bMeet).trans ((join_first TA S aShared aMeet).trans (tail_first RA posA))
  have kLast:K.vertex ⟨l-1+s+(r-1),by omega⟩=RB.vertex ⟨1,by omega⟩:=
    (join_last J U bShared bMeet).trans uLast
  have freshA:∀a b,P.vertex a≠TA.vertex b:=tail_outside P RA posA i firstA cleanPA
  have freshB:∀a b,P.vertex a≠TB.vertex b:=tail_outside P RB posB j firstB cleanPB
  have freshU:∀a b,P.vertex a≠U.vertex b := by
    intro a b
    change P.vertex a≠TB.vertex ⟨r-1-b.val,by have:=b.isLt;omega⟩
    exact freshB a _
  have freshK:∀a b,P.vertex a≠K.vertex b := by
    intro a b same
    rcases join_support J U bShared bMeet b with ⟨t,kt⟩|⟨t,kt⟩
    · rcases join_support TA S aShared aMeet t with ⟨v,tv⟩|⟨v,tv⟩
      · exact freshA a v (same.trans (kt.trans tv))
      · obtain ⟨z,vz⟩:=sSupport v
        exact apart a z (same.trans (kt.trans (tv.trans vz)))
    · exact freshU a t (same.trans kt)
  refine ⟨l-1+s+(r-1),by omega,K,freshK,?_,?_⟩
  · rw [kFirst]
    have step:=RA.step ⟨0,by omega⟩
    rw [firstA] at step
    exact step
  · rw [kLast]
    have step:=RB.step ⟨0,by omega⟩
    rw [firstB] at step
    exact symm _ _ step

#check from_two_routes
#print axioms from_two_routes
end Erdos556External.CompatibleExteriorRoute
