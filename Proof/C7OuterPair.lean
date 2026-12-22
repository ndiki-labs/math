module
import all C7OuterStructure
namespace Erdos556External.C7OuterPair
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths C7CoreTransfer
open C7CoreExclusion C7CoreExpand C7CoreSecond C7OuterGrid C7OuterCross C7OuterSeparate C7NoGift C7OuterGift
open C7OuterStructure
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
open scoped Classical
variable {G : Graph 25} {A B : Finset (Fin 25)} {x y s t : Fin 25}

theorem row_cross (h : Stage G A B) (low : (plus G A B).card≤9)
    (hx : x∈plus G B A) (hy : y∈grow G B A) :
    Route G (grow G B A) (grow G A B) x y := by
  rcases plus_mem.mp hy with old|⟨oy,my⟩
  · obtain ⟨u,v,w,hu,hv,hw,uv,wx,wy,xu,uw,vw,yv⟩ :=
      extended h.other h.core (by have:=h.size;omega) hx old
    exact ⟨u,v,w,base hu,base hv,base hw,uv,wx,wy,xu,uw,vw,yv⟩
  have reach : ∃ u,u∈plus G A B ∧ G.Adj y u ∧ Cross G A B u x := by
    by_cases hit : ∃ u,u∈contacts G (plus G A B) y ∧ u∈A
    · obtain ⟨u,cu,ua⟩ := hit
      exact ⟨u,(member.mp cu).1,(member.mp cu).2,initial h.core h.size ua hx⟩
    push Not at hit
    have grid := h.straight (Or.inl (C7OuterCross.low low hit my))
    obtain ⟨u,hu,uy,_⟩ := contact my y
    exact ⟨u,hu,G.symmetric uy,C7OuterCross.main h.core h.other h.size grid hu hx⟩
  obtain ⟨u,hu,yu,b,a,hb,ha,bx,au,ub,ba,ax⟩ := reach
  have bmem : b∈plus G B A := base hb
  exact ⟨a,u,b,base (base ha),base hu,base bmem,au,bx,diff bmem oy.1,
    G.symmetric ax,G.symmetric ba,ub,yu⟩

theorem later (h : Stage G A B) (low : (plus G A B).card≤9) (free : ¬ContainsExact G 7)
    (os : Away (grow G A B) (grow G B A) s) (ot : Away (grow G A B) (grow G B A) t)
    (st : G.Adj s t) (hx : x∈grow G B A) (hy : y∈grow G B A) (xy : x≠y)
    (xs : G.Adj x s) (yt : G.Adj y t) :
    x∉plus G B A ∧ 2≤(contacts G (plus G A B) x).card := by
  have old : x∉plus G B A :=
    fun e=>along free (apart free h.core h.other h.size).symm (mirror os) (mirror ot)
      hx hy xy xs yt st (row_cross h low e hy)
  exact ⟨old,((plus_mem.mp hx).resolve_left old).2⟩

structure Missing (G : Graph 25) (P Q : Finset (Fin 25)) (x y : Fin 25) : Prop where
  many : 2≤(contacts G P x).card
  many' : 2≤(contacts G P y).card
  exclusion : ∀ b∈contacts G P x,∀ c∈contacts G P y,b≠c→
    Disjoint (contacts G Q b) (contacts G Q c)

theorem paid (h : Stage G A B) (low : (plus G A B).card≤9) (free : ¬ContainsExact G 7)
    (os : Away (grow G A B) (grow G B A) s) (ot : Away (grow G A B) (grow G B A) t)
    (st : G.Adj s t) (hx : x∈grow G B A) (hy : y∈grow G B A) (xy : x≠y)
    (xs : G.Adj x s) (yt : G.Adj y t) :
    (plus G B A).card+2≤(grow G B A).card ∧ Missing G (plus G A B) (plus G B A) x y := by
  obtain ⟨outx,mx⟩ := later h low free os ot st hx hy xy xs yt
  obtain ⟨outy,my⟩ := later h low free ot os (G.symmetric st) hy hx xy.symm yt xs
  constructor
  · have inc : insert x (insert y (plus G B A)) ⊆ grow G B A :=
      Finset.insert_subset_iff.mpr ⟨hx,Finset.insert_subset_iff.mpr ⟨hy,base⟩⟩
    have cap := Finset.card_le_card inc
    rw [Finset.card_insert_of_notMem (by simp [xy,outx]),Finset.card_insert_of_notMem outy] at cap
    omega
  refine ⟨mx,my,?_⟩
  intro b hb c hc bc
  apply Finset.disjoint_left.mpr
  intro a ba ca
  obtain ⟨bp,xb⟩ := member.mp hb
  obtain ⟨cp,yc⟩ := member.mp hc
  obtain ⟨aq,ab⟩ := member.mp ba
  have ac := (member.mp ca).2
  have route : Route G (grow G B A) (grow G A B) x y :=
    ⟨b,c,a,base bp,base cp,base aq,bc,diff aq outx,diff aq outy,xb,ab,ac,yc⟩
  exact along free (apart free h.core h.other h.size).symm (mirror os) (mirror ot)
    hx hy xy xs yt st route

#print axioms paid
end Erdos556External.C7OuterPair
