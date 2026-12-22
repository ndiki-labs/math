module
import all C7OuterCharge
import all C7OuterProfile
import all C7TenTerms
namespace Erdos556External.C7OuterPressure
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths C7CoreTransfer
open C7CoreExclusion C7CoreExpand C7CoreSecond C7OuterGrid C7OuterCross C7OuterSeparate C7NoGift C7OuterGift
open C7OuterLedger C7OuterStructure C7OuterBudget C7OuterNumeric C7OuterProfile C7OuterPair C7OuterCharge
open C7TenFinish
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 26000
open scoped Classical
variable {G : Graph 25} {A B : Finset (Fin 25)} {x y s t : Fin 25}

theorem outside {U V : Finset (Fin 25)} (e : x∈Outer U V) : Away U V x :=
  not_or.mp (fun u=>Finset.mem_compl.mp e (Finset.mem_union.mpr u))

theorem budget_fail (w : Reserves G A B) (free : ¬ContainsExact G 7) (dense : 100≤G.edgeCount)
    (room : (plus G B A).card+2≤(grow G B A).card)
    (cut : need (grow G A B).card (grow G B A).card*(plus G B A).card+
      weight G (plus G A B) (plus G B A)≤(plus G A B).card*(plus G B A).card) : False := by
  have st := w.base
  have lo := w.lower
  have hi := w.upper
  have l := w.small
  have r := w.ordered
  have pq := st.over
  have amin := st.minA
  have bmin := st.minB
  have p := Finset.card_le_card (show A ⊆ plus G A B from base)
  have q := Finset.card_le_card (show B ⊆ plus G B A from base)
  have pl := Finset.card_le_card (show plus G A B ⊆ grow G A B from base)
  have outstanding := w.reserve.2
  rw [Finset.card_compl,Fintype.card_fin,Finset.card_union_of_disjoint w.disjoint] at outstanding
  have formula : (plus G A B ∪ plus G B A)ᶜ.card=25-((plus G A B).card+(plus G B A).card) := by
    rw [Finset.card_compl,Fintype.card_fin,Finset.card_union_of_disjoint (separate free st.core)]
  rw [←incidence (independent free st.core st.other) (independent free st.other st.core)
    (separate free st.core)] at cut
  have bill := strengthened st free _ cut (by omega)
  rw [formula] at bill
  have check := sparse ⟨(grow G A B).card,by omega⟩ lo ⟨(grow G B A).card,by omega⟩ r
    (by simp;omega) ⟨(plus G A B).card,by omega⟩ (by simp;omega) pl
    ⟨(plus G B A).card,by omega⟩ (by simp;omega) room (by simp;omega)
  exact Nat.not_le.mpr check ((Nat.add_le_add_left dense _).trans bill)

theorem unique (w : Reserves G A B) (free : ¬ContainsExact G 7) (dense : 100≤G.edgeCount)
    (low : (grow G A B).card≤8 ∨ (grow G B A).card≤10)
    (os : s∈Outer (grow G A B) (grow G B A)) (ot : t∈Outer (grow G A B) (grow G B A))
    (st : G.Adj s t) (hx : x∈grow G B A) (hy : y∈grow G B A)
    (xs : G.Adj x s) (yt : G.Adj y t) : x=y := by
  by_contra d
  have cap := (Finset.card_le_card (show plus G A B ⊆ grow G A B from base)).trans w.small
  obtain ⟨room,h⟩ := paid w.base cap free (outside os) (outside ot) st hx hy d xs yt
  apply budget_fail w free dense room
  rw [need,ite_eq_left low,one_mul]
  exact first h

theorem forced (w : Reserves G A B) (free : ¬ContainsExact G 7) (dense : 100≤G.edgeCount)
    (low : (grow G A B).card≤8 ∨ (grow G B A).card≤10)
    (os : s∈Outer (grow G A B) (grow G B A)) (ot : t∈Outer (grow G A B) (grow G B A))
    (heavy : Heavy G (grow G B A) s) (hit : ∃ b∈grow G B A,G.Adj t b) : ¬G.Adj s t := by
  intro st
  obtain ⟨b,hb,tb⟩ := hit
  obtain ⟨a,ha,as',ab⟩ := contact (G:=G) (A:=grow G B A) (x:=s) heavy b
  exact ab (unique w free dense low os ot st ha hb as' (G.symmetric tb))

theorem no_short {u v : Fin 25} (w : Reserves G A B) (free : ¬ContainsExact G 7)
    (os : s∈Outer (grow G A B) (grow G B A)) (ot : t∈Outer (grow G A B) (grow G B A))
    (ou : u∈Outer (grow G A B) (grow G B A)) (ov : v∈Outer (grow G A B) (grow G B A))
    (dist : [s,t,u,v].Nodup) (su : G.Adj s u) (uv : G.Adj u v) (vt : G.Adj v t)
    (hx : x∈grow G B A) (hy : y∈grow G B A) (xy : x≠y)
    (xs : G.Adj x s) (yt : G.Adj y t) :
    Disjoint (contacts G (plus G A B) x) (contacts G (plus G A B) y) := by
  apply Finset.disjoint_left.mpr
  intro b hb hc
  obtain ⟨bp,xb⟩ := member.mp hb
  have byy := (member.mp hc).2
  have inL : b∈grow G A B := base bp
  have bx : b≠x := fun e=>Finset.disjoint_left.mp w.disjoint inL (e.symm ▸ hx)
  have by' : b≠y := fun e=>Finset.disjoint_left.mp w.disjoint inL (e.symm ▸ hy)
  have xr {i : Fin 25} (oi : i∈Outer (grow G A B) (grow G B A)) : x≠i := diff hx (outside oi).2
  have yr {i : Fin 25} (oi : i∈Outer (grow G A B) (grow G B A)) : y≠i := diff hy (outside oi).2
  have br {i : Fin 25} (oi : i∈Outer (grow G A B) (grow G B A)) : b≠i := diff inL (outside oi).1
  refine closed free x b y t v u s ?_ xb xs (G.symmetric byy) yt (G.symmetric vt)
    (G.symmetric uv) (G.symmetric su)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,
    and_true] at dist
  obtain ⟨⟨st,su',sv⟩,⟨tu,tv⟩,uv'⟩ := dist
  simp [bx.symm,xy,xr os,xr ot,xr ou,xr ov,by',br os,br ot,br ou,br ov,
    yr os,yr ot,yr ou,yr ov,tv,tu,Ne.symm st,Ne.symm uv',Ne.symm sv,Ne.symm su']

#print axioms forced
#print axioms no_short
end Erdos556External.C7OuterPressure
