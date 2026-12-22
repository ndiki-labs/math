module
import all C7OuterGrid
namespace Erdos556External.C7OuterCross
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths C7CoreTransfer
open C7CoreExclusion C7CoreExpand C7CoreSecond C7OuterGrid
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
open scoped Classical

variable {n : Nat} {G : Graph n} {A B : Finset (Fin n)} {x y : Fin n}

def Cross (G : Graph n) (A B : Finset (Fin n)) (x y : Fin n) : Prop :=
  ∃ b a,b∈B ∧ a∈A ∧ b≠y ∧ a≠x ∧ G.Adj x b ∧ G.Adj b a ∧ G.Adj a y

theorem reverse (p : Cross G A B x y) : Cross G B A y x := by
  obtain ⟨b,a,hb,ha,byy,ax,xb,ba,ay⟩ := p
  exact ⟨a,b,ha,hb,ax,byy,G.symmetric ay,G.symmetric ba,G.symmetric xb⟩

theorem initial (cl : Clean G A B) (size : A.card+B.card≤21) (hx : x∈A)
    (hy : y∈plus G B A) : Cross G A B x y := by
  rcases plus_mem.mp hy with b|⟨oy,my⟩
  · exact cl.three size _ hx _ b
  obtain ⟨a,ha,ay,ax⟩ := contact my x
  obtain ⟨b,hb,xb,ab⟩ := cl.meet _ hx _ ha
  exact ⟨b,a,hb,ha,diff hb oy.1,ax,xb,G.symmetric ab,ay⟩

theorem full (r : Grid G A B) (ox : Away A B x) (oy : Away B A y)
    (mx : 2≤(contacts G B x).card) (my : 2≤(contacts G A y).card) : Cross G A B x y := by
  obtain ⟨a,ha,ay,_⟩ := contact my y
  obtain ⟨c,hc,cy,ca⟩ := contact my a
  obtain ⟨b,hb,bx,_⟩ := contact mx x
  obtain ⟨d,hd,dx,db⟩ := contact mx b
  rcases r _ ha _ hc ca.symm _ hb _ hd db.symm with e|e|e|e
  · exact ⟨b,a,hb,ha,diff hb oy.1,diff ha ox.1,G.symmetric bx,G.symmetric e,ay⟩
  · exact ⟨d,a,hd,ha,diff hd oy.1,diff ha ox.1,G.symmetric dx,G.symmetric e,ay⟩
  · exact ⟨b,c,hb,hc,diff hb oy.1,diff hc ox.1,G.symmetric bx,G.symmetric e,cy⟩
  exact ⟨d,c,hd,hc,diff hd oy.1,diff hc ox.1,G.symmetric dx,G.symmetric e,cy⟩

theorem main (cl : Clean G A B) (rev : Clean G B A) (size : A.card+B.card≤21) (r : Grid G A B)
    (hx : x∈plus G A B) (hy : y∈plus G B A) : Cross G A B x y := by
  rcases plus_mem.mp hx with h|⟨ox,mx⟩
  · exact initial cl size h hy
  rcases plus_mem.mp hy with h|⟨oy,my⟩
  · exact reverse (initial rev (by omega) h hx)
  exact full r ox oy mx my

theorem low {t : Fin n} (small : (plus G A B).card≤9)
    (none : ∀ x,x∈contacts G (plus G A B) t→x∉A)
    (many : 2≤(contacts G (plus G A B) t).card) : A.card≤7 := by
  have p : A ∪ contacts G (plus G A B) t ⊆ plus G A B :=
    Finset.union_subset base (Finset.filter_subset _ _)
  have d : Disjoint A (contacts G (plus G A B) t) :=
    Finset.disjoint_left.mpr (fun {_} h k=>none _ k h)
  have bill := Finset.card_le_card p
  rw [Finset.card_union_of_disjoint d] at bill
  omega

theorem choose (cl : Clean G A B) (rev : Clean G B A) (size : A.card+B.card≤21)
    (grid : A.card≤7 ∨ B.card≤7 → Grid G A B)
    (small : (plus G A B).card≤9 ∨ (plus G B A).card≤9)
    {s t : Fin n} (ms : 2≤(contacts G (plus G A B) s).card)
    (mt : 2≤(contacts G (plus G B A) t).card) :
    ∃ x y,x∈plus G A B ∧ y∈plus G B A ∧ G.Adj x s ∧ G.Adj y t ∧ Cross G A B x y := by
  obtain ⟨x,hx,xs,_⟩ := contact ms s
  obtain ⟨y,hy,yt,_⟩ := contact mt t
  by_cases first : ∃ z,z∈contacts G (plus G A B) s ∧ z∈A
  · obtain ⟨z,hz,za⟩ := first
    obtain ⟨zp,sz⟩ := member.mp hz
    exact ⟨z,y,zp,hy,G.symmetric sz,yt,initial cl size za hy⟩
  by_cases second : ∃ z,z∈contacts G (plus G B A) t ∧ z∈B
  · obtain ⟨z,hz,zb⟩ := second
    obtain ⟨zp,tz⟩ := member.mp hz
    exact ⟨x,z,hx,zp,xs,G.symmetric tz,reverse (initial rev (by omega) zb hx)⟩
  push Not at first second
  have g := grid (small.imp (fun h=>low h first ms) (fun h=>low h second mt))
  exact ⟨x,y,hx,hy,xs,yt,main cl rev size g hx hy⟩

#print axioms choose
end Erdos556External.C7OuterCross
