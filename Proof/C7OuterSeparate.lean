module
import all C7OuterCross
namespace Erdos556External.C7OuterSeparate
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths C7CoreTransfer
open C7CoreExclusion C7CoreExpand C7CoreSecond C7OuterGrid C7OuterCross
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 26000
open scoped Classical
variable {n : Nat} {G : Graph n} {A B : Finset (Fin n)} {x y z : Fin n}

theorem along {s t : Fin n} (absent : ¬ContainsExact G 7) (part : Disjoint A B)
    (os : Away A B s) (ot : Away A B t) (hx : x∈A) (hy : y∈A)
    (xy : x≠y) (xs : G.Adj x s) (yt : G.Adj y t) (st : G.Adj s t)
    (r : Route G A B x y) : False := by
  obtain ⟨b,c,a,hb,hc,ha,bc,ax,ay,xb,ba,ca,yc⟩ := r
  have ab {i j} (h : i∈A) (k : j∈B) : i≠j := fun e=>Finset.disjoint_left.mp part h (e.symm ▸ k)
  refine closed absent x b a c y t s ?_ xb xs ba (G.symmetric ca) (G.symmetric yc) yt (G.symmetric st)
  simp [ab hx hb,ax.symm,ab hx hc,xy,diff hx ot.1,diff hx os.1,
    (ab ha hb).symm,bc,(ab hy hb).symm,diff hb ot.2,diff hb os.2,ab ha hc,ay,
    diff ha ot.1,diff ha os.1,(ab hy hc).symm,diff hc ot.2,diff hc os.2,
    diff hy ot.1,diff hy os.1,(C7TriangleGap.ne st).symm]

theorem across {s t u : Fin n} (absent : ¬ContainsExact G 7) (part : Disjoint A B)
    (os : Away A B s) (ot : Away A B t) (ou : Away A B u) (hx : x∈A) (hy : y∈B)
    (st : s≠t) (xs : G.Adj x s) (yt : G.Adj y t) (su : G.Adj s u) (tu : G.Adj t u)
    (r : Cross G A B x y) : False := by
  obtain ⟨b,a,hb,ha,byy,ax,xb,ba,ay⟩ := r
  have ab {i j} (h : i∈A) (k : j∈B) : i≠j := fun e=>Finset.disjoint_left.mp part h (e.symm ▸ k)
  refine closed absent x b a y t u s ?_ xb xs ba ay yt tu (G.symmetric su)
  simp [ab hx hb,ax.symm,ab hx hy,diff hx ot.1,diff hx ou.1,diff hx os.1,
    (ab ha hb).symm,byy,diff hb ot.2,diff hb ou.2,diff hb os.2,ab ha hy,
    diff ha ot.1,diff ha ou.1,diff ha os.1,diff hy ot.2,diff hy ou.2,diff hy os.2,
    C7TriangleGap.ne tu,st.symm,(C7TriangleGap.ne su).symm]

theorem avoid (absent : ¬ContainsExact G 7) (cl : Clean G A B) (rev : Clean G B A)
    (size : A.card+B.card≤21) (grid : A.card≤7 ∨ B.card≤7 → Grid G A B)
    (small : (plus G A B).card≤9 ∨ (plus G B A).card≤9)
    (oz : Away (grow G A B) (grow G B A) z) (hx : x∈grow G A B) (hy : y∈grow G B A)
    (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  have out := outside oz
  rcases plus_mem.mp hx with a|⟨ox,mx⟩ <;> rcases plus_mem.mp hy with b|⟨oy,my⟩
  · exact uniqueSide absent cl rev size out a b xz yz
  · obtain ⟨v,hv,vy,ne⟩ := contact my x
    exact along absent (separate absent cl) (mirror oy) out hv a ne vy xz yz (extended cl rev size hv a)
  · obtain ⟨v,hv,vx,ne⟩ := contact mx y
    exact along absent (separate absent rev) (mirror ox) (mirror out) hv b ne vx yz xz
      (extended rev cl (by omega) hv b)
  obtain ⟨v,u,hv,hu,vy,ux,r⟩ := C7OuterCross.choose cl rev size grid small my mx
  have neq : y≠x := fun e=>Finset.disjoint_left.mp (apart absent cl rev size) hx (e ▸ hy)
  have route : Cross G (plus G A B) (plus G B A) v u := by
    obtain ⟨b,a,hb,ha,byy,ax,xb,ba,ay⟩ := r
    exact ⟨b,a,base hb,base ha,byy,ax,xb,ba,ay⟩
  exact across absent (separate absent cl) (mirror oy) ox out hv hu neq vy ux yz xz route

#print axioms avoid
end Erdos556External.C7OuterSeparate
