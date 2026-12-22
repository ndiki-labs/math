module
import all C7CoreExpand
namespace Erdos556External.C7CoreSecond
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths C7CoreTransfer
open C7CoreExclusion C7CoreExpand
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 26000
open scoped Classical

variable {n : Nat} {G : Graph n} {A B : Finset (Fin n)} {x y z : Fin n}

def Route (G : Graph n) (A B : Finset (Fin n)) (x y : Fin n) : Prop :=
  ∃ b c a,b∈B ∧ c∈B ∧ a∈A ∧ b≠c ∧ a≠x ∧ a≠y ∧
    G.Adj x b ∧ G.Adj b a ∧ G.Adj c a ∧ G.Adj y c

theorem reverse (p : Route G A B x y) : Route G A B y x := by
  obtain ⟨b,c,a,hb,hc,ha,bc,ax,ay,xb,ba,ca,yc⟩ := p
  exact ⟨c,b,a,hc,hb,ha,bc.symm,ay,ax,yc,ca,ba,xb⟩

theorem old_new (cl : Clean G A B) (size : A.card+B.card≤21)
    (hx : x∈A) (oy : Away A B y) (my : 2≤(contacts G B y).card) :
    Route G (plus G A B) (plus G B A) x y := by
  obtain ⟨c,hc,cy,_⟩ := contact my y
  obtain ⟨b,a,hb,ha,bc,ax,xb,ba,ac⟩ := cl.three size _ hx _ hc
  exact ⟨b,c,a,base hb,base hc,base ha,bc,ax,diff ha oy.1,xb,ba,G.symmetric ac,G.symmetric cy⟩

theorem extended (cl : Clean G A B) (rev : Clean G B A) (size : A.card+B.card≤21)
    (hx : x∈plus G A B) (hy : y∈plus G A B) :
    Route G (plus G A B) (plus G B A) x y := by
  rcases plus_mem.mp hx with a|⟨ox,mx⟩ <;> rcases plus_mem.mp hy with b|⟨oy,my⟩
  · obtain ⟨u,v,r,hu,hv,hr,uv,_,_,rx,ry,xu,ur,vr,yv⟩ := cl.four _ a _ b x
    exact ⟨u,v,r,base hu,base hv,base hr,uv,rx,ry,xu,ur,vr,yv⟩
  · exact old_new cl size a oy my
  · exact reverse (old_new cl size b ox mx)
  obtain ⟨u,hu,ux,_⟩ := contact mx x
  obtain ⟨v,hv,vy,vu⟩ := contact my u
  obtain ⟨a,ha,ua,va⟩ := rev.meet _ hu _ hv
  exact ⟨u,v,a,base hu,base hv,base ha,vu.symm,diff ha ox.1,diff ha oy.1,
    G.symmetric ux,ua,va,G.symmetric vy⟩

noncomputable def grow (G : Graph n) (A B : Finset (Fin n)) :=
  plus G (plus G A B) (plus G B A)

variable (absent : ¬ContainsExact G 7)
include absent

theorem clean (cl : Clean G A B) (rev : Clean G B A) (size : A.card+B.card≤21) :
    ∀ x∈grow G A B,∀ y∈grow G A B,¬G.Adj x y := by
  intro s hs t ht st
  rcases plus_mem.mp hs with left|⟨os,ms⟩ <;> rcases plus_mem.mp ht with right|⟨ot,mt⟩
  · exact independent absent cl rev _ left _ right st
  · obtain ⟨y,hy,yt,_⟩ := contact mt t
    exact uniqueSide absent cl rev size ot left hy st yt
  · obtain ⟨y,hy,ys,_⟩ := contact ms s
    exact uniqueSide absent cl rev size os right hy (G.symmetric st) ys
  obtain ⟨x,hx,xs,_⟩ := contact ms s
  obtain ⟨y,hy,yt,yx⟩ := contact mt x
  obtain ⟨b,c,a,hb,hc,ha,bc,ax,ay,xb,ba,ca,yc⟩ := extended rev cl (by omega) hx hy
  have ab {i j} (h : i∈plus G B A) (k : j∈plus G A B) : i≠j :=
    fun e=>Finset.disjoint_left.mp (separate absent rev) h (e.symm ▸ k)
  refine closed absent x b a c y t s ?_ xb xs ba (G.symmetric ca) (G.symmetric yc) yt (G.symmetric st)
  simp [ab hx hb,ax.symm,ab hx hc,yx.symm,diff hx ot.2,diff hx os.2,
    (ab ha hb).symm,bc,(ab hy hb).symm,diff hb ot.1,diff hb os.1,ab ha hc,ay,
    diff ha ot.2,diff ha os.2,(ab hy hc).symm,diff hc ot.1,diff hc os.1,
    diff hy ot.2,diff hy os.2,(C7TriangleGap.ne st).symm]

theorem apart (cl : Clean G A B) (rev : Clean G B A) (size : A.card+B.card≤21) :
    Disjoint (grow G A B) (grow G B A) := by
  apply Finset.disjoint_left.mpr
  intro t hs ht
  rcases plus_mem.mp hs with left|⟨os,ms⟩ <;> rcases plus_mem.mp ht with right|⟨ot,mt⟩
  · exact Finset.disjoint_left.mp (separate absent cl) left right
  · exact ot.2 left
  · exact os.2 right
  obtain ⟨x,hx,xt,_⟩ := contact mt t
  obtain ⟨y,hy,yt,_⟩ := contact ms t
  exact uniqueSide absent cl rev size os hx hy xt yt

#print axioms clean
#print axioms apart
end Erdos556External.C7CoreSecond
