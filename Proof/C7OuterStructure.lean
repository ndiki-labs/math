module
import all C7OuterLarge
namespace Erdos556External.C7OuterStructure
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths C7CoreTransfer
open C7CoreExclusion C7CoreExpand C7CoreSecond C7OuterGrid C7OuterCross C7OuterSeparate C7NoGift C7OuterGift
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
open scoped Classical

structure Stage (G : Graph 25) (A B : Finset (Fin 25)) : Prop where
  over : 12≤A.card+B.card
  size : A.card+B.card≤21
  minA : 5≤A.card
  minB : 5≤B.card
  core : Clean G A B
  other : Clean G B A
  straight : A.card≤7 ∨ B.card≤7 → Grid G A B
  small : (plus G A B).card≤9 ∨ (plus G B A).card≤9
  low : (grow G A B).card≤9 ∨ (grow G B A).card≤9

variable {G : Graph 25} {A B : Finset (Fin 25)}

theorem swapped (s : Stage G A B) : Stage G B A :=
  ⟨by have:=s.over;omega,by have:=s.size;omega,s.minB,s.minA,s.other,s.core,
    fun h=>transpose (s.straight h.symm),s.small.symm,s.low.symm⟩

theorem lower {m : Nat} {H : Graph m} {U V : Finset (Fin m)} (s : Shore H U V) :
    5≤U.card := by
  by_cases e : m=12
  · exact (small_order s e).1
  have h := minSide s
  have := s.size
  unfold cutoff at h
  split_ifs at h <;> omega

theorem stage (absent : ¬ContainsExact G 7) (ng : NoGift G) (dense : 100≤G.edgeCount) :
    ∃ A B,Stage G A B := by
  obtain ⟨m,f,hd⟩ := core G dense absent
  obtain ⟨U,V,h⟩ := shores hd
  let A := U.map f
  let B := V.map f
  have up := C7OuterLarge.bound f h absent ng
  have vp := C7OuterLarge.bound f (C7CoreSides.flip h) absent ng
  have cl : Clean G A B := profiled f h up vp
  have rev : Clean G B A := profiled f (C7CoreSides.flip h) vp up
  have ac : A.card=U.card := Finset.card_map _
  have bc : B.card=V.card := Finset.card_map _
  have total := sizes h
  have lo := h.size
  have hi : A.card+B.card≤21 := by
    by_contra! big
    exact sides ng cl.left cl.right (by omega) (by omega)
      (fun _ oz _ hx _ hy e d=>mixed absent cl oz hx hy e d)
  have small : (plus G A B).card≤9 ∨ (plus G B A).card≤9 := by
    by_contra! big
    exact sides ng (independent absent cl rev) (independent absent rev cl) big.1 big.2
      (fun _ oz _ hx _ hy e d=>uniqueSide absent cl rev hi oz hx hy e d)
  have grid : A.card≤7 ∨ B.card≤7→Grid G A B := C7OuterGrid.mapped f h
  have low : (grow G A B).card≤9 ∨ (grow G B A).card≤9 := by
    by_contra! big
    exact sides ng (clean absent cl rev hi) (clean absent rev cl (by omega)) big.1 big.2
      (fun _ oz _ hx _ hy e d=>avoid absent cl rev hi grid small oz hx hy e d)
  exact ⟨A,B,by omega,hi,by have:=lower h;omega,by have:=lower (C7CoreSides.flip h);omega,
    cl,rev,grid,small,low⟩

theorem single (absent : ¬ContainsExact G 7) (ng : NoGift G) (dense : 100≤G.edgeCount) :
    ∃ A B,Stage G A B ∧ (grow G A B).card≤9 ∧ (grow G A B).card≤(grow G B A).card := by
  obtain ⟨A,B,s⟩ := stage absent ng dense
  have := s.low
  rcases le_total (grow G A B).card (grow G B A).card with h|h
  · exact ⟨A,B,s,by omega,h⟩
  exact ⟨B,A,swapped s,by omega,h⟩

#print axioms single
end Erdos556External.C7OuterStructure
