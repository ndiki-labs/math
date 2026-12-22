module
import all C7CoreTransfer
namespace Erdos556External.C7CoreExclusion
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths C7CoreTransfer
open C7TrianglePaths C7ThetaRules C7ThetaTrace
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

variable {n : Nat} {G : Graph n} {A B : Finset (Fin n)}

def Away (A B : Finset (Fin n)) (z : Fin n) := z∉A ∧ z∉B

theorem diff {x y : Fin n} {U : Finset (Fin n)} (hx : x∈U) (hy : y∉U) : x≠y :=
  fun e=>hy (e ▸ hx)

variable (absent : ¬ContainsExact G 7)
include absent
theorem closed (a b x u z v y : Fin n)
    (once : [a,b,x,u,z,v,y].Nodup)
    (h01 : G.Adj a b)
    (h06 : G.Adj a y)
    (h12 : G.Adj b x)
    (h23 : G.Adj x u)
    (h34 : G.Adj u z)
    (h45 : G.Adj z v)
    (h56 : G.Adj v y)
    : False := by
  have no : Avoid G 7 10709211306120119833869583803220034 := fun _ h s=>contradiction (p:=0) (code:=1144132800) absent h s (by decide +kernel)
  refine list_bad no _ rfl once a ?_
  intro i j hit
  have items : ∀ i j : Fin 7,arc 10709211306120119833869583803220034 i.val j.val=true→i=0 ∧ j=1 ∨ i=0 ∧ j=6 ∨ i=1 ∧ j=2 ∨ i=2 ∧ j=3 ∨ i=3 ∧ j=4 ∨ i=4 ∧ j=5 ∨ i=5 ∧ j=6 ∨ i=1 ∧ j=0 ∨ i=6 ∧ j=0 ∨ i=2 ∧ j=1 ∨ i=3 ∧ j=2 ∨ i=4 ∧ j=3 ∨ i=5 ∧ j=4 ∨ i=6 ∧ j=5 := by decide +kernel
  rcases items i j hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h01
  · exact h06
  · exact h12
  · exact h23
  · exact h34
  · exact h45
  · exact h56
  · exact G.symmetric h01
  · exact G.symmetric h06
  · exact G.symmetric h12
  · exact G.symmetric h23
  · exact G.symmetric h34
  · exact G.symmetric h45
  · exact G.symmetric h56

variable {s t u x y : Fin n}

theorem mixed (cl : Clean G A B) (out : Away A B s) (hx : x∈A) (hy : y∈B)
    (xs : G.Adj x s) (ys : G.Adj y s) : False := by
  obtain ⟨b,c,a,d,hb,hc,ha,hd,bc,byy,cy,ax,dx,ad,xb,ba,ca,dc,dy⟩ := cl.five _ hx _ hy
  have ab {i j} (h : i∈A) (k : j∈B) : i≠j := fun e=>Finset.disjoint_left.mp cl.apart h (e.symm ▸ k)
  refine closed absent x b a c d y s ?_ xb xs ba (G.symmetric ca) (G.symmetric dc) dy ys
  simp [ab hx hb,ax.symm,ab hx hc,dx.symm,ab hx hy,diff hx out.1,
    (ab ha hb).symm,bc,(ab hd hb).symm,byy,diff hb out.2,ab ha hc,ad,
    ab ha hy,diff ha out.1,(ab hd hc).symm,cy,diff hc out.2,ab hd hy,diff hd out.1,diff hy out.2]

theorem internal (cl : Clean G A B) (os : Away A B s) (ot : Away A B t) (hx : x∈A) (hy : y∈A)
    (xy : x≠y) (xs : G.Adj x s) (yt : G.Adj y t) (st : G.Adj s t) : False := by
  obtain ⟨b,c,a,hb,hc,ha,bc,_,_,ax,ay,xb,ba,ca,yc⟩ := cl.four _ hx _ hy s
  have ab {i j} (h : i∈A) (k : j∈B) : i≠j := fun e=>Finset.disjoint_left.mp cl.apart h (e.symm ▸ k)
  refine closed absent x b a c y t s ?_ xb xs ba (G.symmetric ca) (G.symmetric yc) yt (G.symmetric st)
  simp [ab hx hb,ax.symm,ab hx hc,xy,diff hx ot.1,diff hx os.1,
    (ab ha hb).symm,bc,(ab hy hb).symm,diff hb ot.2,diff hb os.2,ab ha hc,ay,
    diff ha ot.1,diff ha os.1,(ab hy hc).symm,diff hc ot.2,diff hc os.2,
    diff hy ot.1,diff hy os.1,(C7TriangleGap.ne st).symm]

theorem opposite (cl : Clean G A B) (small : A.card+B.card≤21)
    (os : Away A B s) (ot : Away A B t) (ou : Away A B u) (hx : x∈A) (hy : y∈B)
    (st : s≠t) (xs : G.Adj x s) (yt : G.Adj y t) (su : G.Adj s u) (tu : G.Adj t u) : False := by
  obtain ⟨b,a,hb,ha,byy,ax,xb,ba,ay⟩ := cl.three small _ hx _ hy
  have ab {i j} (h : i∈A) (k : j∈B) : i≠j := fun e=>Finset.disjoint_left.mp cl.apart h (e.symm ▸ k)
  refine closed absent x b a y t u s ?_ xb xs ba ay yt tu (G.symmetric su)
  simp [ab hx hb,ax.symm,ab hx hy,diff hx ot.1,diff hx ou.1,diff hx os.1,
    (ab ha hb).symm,byy,diff hb ot.2,diff hb ou.2,diff hb os.2,ab ha hy,
    diff ha ot.1,diff ha ou.1,diff ha os.1,diff hy ot.2,diff hy ou.2,diff hy os.2,
    C7TriangleGap.ne tu,st.symm,(C7TriangleGap.ne su).symm]

#print axioms mixed
#print axioms internal
#print axioms opposite
end Erdos556External.C7CoreExclusion
