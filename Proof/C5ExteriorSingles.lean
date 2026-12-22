module
public meta import Lean.PrivateName
import all C5NeighbourhoodBudget

/-! Christian Hissibini, private. Exterior single rows can be joined
only when their anchors coincide. A double row touching an active
neighbour must contain every neighbour of that contact. -/
namespace Erdos556External.C5ExteriorSingles

open RamseyC12 C12RimSplice C12ShortCircumference C5NeighbourhoodExterior
open C5NeighbourhoodReserve C5NeighbourhoodBudget C5NeighbourhoodDissociation
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "singleCycle%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5NeighbourhoodExterior name.getId))

private theorem outside {n : Nat} (G : Graph n) (v x : Fin n) (hx : x∈exterior G v) :
    v≠x ∧ ¬(relation G).Adj v x := by
  have notIn := (Finset.mem_sdiff.mp hx).2
  exact ⟨fun eq=>notIn (eq ▸ Finset.mem_insert_self _ _),
    fun link=>notIn (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,link⟩))⟩

theorem same_anchor {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬G.ContainsCycle 5)
    {x y a b : Fin n} (hx : x∈exterior G v) (hy : y∈exterior G v)
    (first : a∈row G v x) (last : b∈row G v y) (link : (relation G).Adj x y) : a=b := by
  by_contra unequal
  obtain ⟨vX,xFar⟩ := outside G v x hx
  obtain ⟨vY,yFar⟩ := outside G v y hy
  obtain ⟨va,xa⟩ := (Finset.mem_filter.mp first).2
  obtain ⟨vb,yb⟩ := (Finset.mem_filter.mp last).2
  have ay : a≠y := fun eq=>yFar (eq ▸ va)
  have xb : x≠b := fun eq=>xFar (eq.symm ▸ vb)
  exact avoid ((singleCycle% Erdos556External.C5NeighbourhoodExterior.cycle)
    G v a x y b va ((relation G).symmetric xa) link yb ((relation G).symmetric vb) vX vY ay unequal xb)

theorem single_size {n : Nat} (G : Graph n) (v x : Fin n) (hx : x∈singleRows G v) :
    (row G v x).card=1 := by
  obtain ⟨low,noZero⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨_,noMulti⟩ := Finset.mem_sdiff.mp low
  have active : (row G v x).card≠0 := fun eq=>noZero (Finset.mem_filter.mpr ⟨low,eq⟩)
  have few : ¬2≤(row G v x).card := fun h=>noMulti
    (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp low).1,h⟩)
  omega

theorem single_edge_cap {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬G.ContainsCycle 5) :
    G.edgeCountIn (singleRows G v).toList≤(singleRows G v).card := by
  classical
  let L := singleRows G v
  apply C5NeighbourhoodEdges.at_most_vertices G L
  have body (x : Fin n) (hx : x∈L) : x∈exterior G v :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
  have anchor (x : Fin n) (hx : x∈L) : ∃ a,a∈row G v x :=
    Finset.card_pos.mp (by rw [single_size G v x hx];decide)
  intro a ha b hb c hc d hd ac ad bd ab bc cd
  obtain ⟨i,ai⟩ := anchor a ha
  obtain ⟨j,bj⟩ := anchor b hb
  obtain ⟨k,ck⟩ := anchor c hc
  obtain ⟨l,dl⟩ := anchor d hd
  have ij := same_anchor G v avoid (body a ha) (body b hb) ai bj ab
  have jk := same_anchor G v avoid (body b hb) (body c hc) bj ck bc
  have kl := same_anchor G v avoid (body c hc) (body d hd) ck dl cd
  let S := ({a,b,c,d} : Finset (Fin n))
  have linked (x : Fin n) (hx : x∈S) : (relation G).Adj i x := by
    have atI (p : Fin n) (hp : i∈row G v p) : (relation G).Adj i p :=
      (relation G).symmetric (Finset.mem_filter.mp hp).2.2
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact atI _ ai
    · exact atI _ (ij.symm ▸ bj)
    · exact atI _ ((ij.trans jk).symm ▸ ck)
    exact atI _ ((ij.trans (jk.trans kl)).symm ▸ dl)
  have forbidden := C5NeighbourhoodDegree.no_three G i S linked avoid
  exact forbidden a (by simp [S]) b (by simp [S]) c (by simp [S]) d (by simp [S]) ac ad bd ab bc cd

theorem row_closed {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬G.ContainsCycle 5)
    {x a b : Fin n} (hx : x∈exterior G v) (many : 2≤(row G v x).card)
    (contact : a∈row G v x) (nearB : b∈near G v) (edge : (relation G).Adj a b) :
    b∈row G v x := by
  by_contra absent
  obtain ⟨c,fromX,ca⟩ := Finset.exists_mem_ne (by omega : 1<(row G v x).card) a
  have cb : c≠b := fun eq=>absent (eq ▸ fromX)
  obtain ⟨vc,xc⟩ := (Finset.mem_filter.mp fromX).2
  obtain ⟨va,xa⟩ := (Finset.mem_filter.mp contact).2
  have vb : (relation G).Adj v b := (Finset.mem_filter.mp nearB).2
  obtain ⟨vx,xFar⟩ := outside G v x hx
  have va' : v≠a := fun eq=>(relation G).loopless a (eq ▸ va)
  have xb : x≠b := fun eq=>xFar (eq.symm ▸ vb)
  exact avoid ((singleCycle% Erdos556External.C5NeighbourhoodExterior.cycle)
    G v c x a b vc ((relation G).symmetric xc) xa edge ((relation G).symmetric vb) vx va' ca cb xb)

macro "singleAcross%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5NeighbourhoodBudget name.getId))

theorem nonlink_of_multiple {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬G.ContainsCycle 5)
    {x y : Fin n} (hx : x∈multiple G v) (hy : y∈exterior G v)
    (activeY : (row G v y).Nonempty) : ¬(relation G).Adj x y := by
  obtain ⟨inside,many⟩ := Finset.mem_filter.mp hx
  obtain ⟨notX,xFar⟩ := outside G v x inside
  obtain ⟨notY,yFar⟩ := outside G v y hy
  exact no_edge G v avoid xFar yFar notX notY many activeY

theorem exterior_cap {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬G.ContainsCycle 5) :
    let E := exterior G v
    let Z := zeroRows G v
    let L := singleRows G v
    G.edgeCountIn E.toList≤(E.card-Z.card)*Z.card+L.card+Z.card*(Z.card-1)/2 := by
  classical
  intro E Z L
  let M := multiple G v
  let R := lowerRows G v
  have mInside : M⊆E := Finset.filter_subset _ _
  have zInside : Z⊆R := Finset.filter_subset _ _
  obtain ⟨source,apart,counts⟩ := (singleAcross% Erdos556External.C5NeighbourhoodBudget.partition) E M mInside
  obtain ⟨cut,sep,size⟩ := (singleAcross% Erdos556External.C5NeighbourhoodBudget.partition) R Z zInside
  change M∪R=E at source
  change Disjoint M R at apart
  change M.card+R.card=E.card at counts
  change Z∪L=R at cut
  change Disjoint Z L at sep
  change Z.card+L.card=R.card at size
  have mFree : G.edgeCountIn M.toList=0 := by
    apply C5NeighbourhoodEdges.no_edges
    intro x hx y hy
    obtain ⟨go,many⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hy)
    exact Bool.eq_false_of_not_eq_true
      (nonlink_of_multiple G v avoid (Finset.mem_toList.mp hx) go (Finset.card_pos.mp (by omega)))
  have intoZ (x : Fin n) (hx : x∈M) : R.filter (fun y=>G.adj x y=true)⊆Z := by
    intro y hy
    obtain ⟨inR,edge⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨inR,?_⟩
    exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (fun positive=>
      nonlink_of_multiple G v avoid hx (Finset.mem_sdiff.mp inR).1 positive edge))
  have mCross : G.cutCount M.toList R.toList≤M.card*Z.card := by
    rw [(singleAcross% Erdos556External.C5NeighbourhoodBudget.across)]
    simpa [Finset.sum_const,Nat.nsmul_eq_mul] using
      Finset.sum_le_sum (s:=M) (fun x hx=>Finset.card_le_card (intoZ x hx))
  have zCross : G.cutCount Z.toList L.toList≤Z.card*L.card := by
    rw [(singleAcross% Erdos556External.C5NeighbourhoodBudget.across)]
    simpa [Finset.sum_const,Nat.nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Z) (fun x _=>Finset.card_le_card
        (Finset.filter_subset (fun y=>G.adj x y=true) L))
  have zCap := G.edgeCountIn_le_pairBudget Z.toList
  rw [Finset.length_toList,pairBudget_eq] at zCap
  have lCap := single_edge_cap G v avoid
  change G.edgeCountIn L.toList≤L.card at lCap
  have first := C5NeighbourhoodEdges.edge_split G M R apart
  have second := C5NeighbourhoodEdges.edge_split G Z L sep
  rw [source,mFree,Nat.zero_add] at first
  rw [cut] at second
  have merged : (E.card-Z.card)*Z.card=M.card*Z.card+Z.card*L.card := by
    have eq : E.card-Z.card=M.card+L.card := by omega
    rw [eq,Nat.add_mul,Nat.mul_comm L.card Z.card]
  rw [merged]
  omega

private theorem active_neighbour {n : Nat} (G : Graph n) (v a : Fin n) (ha : a∈active G v) :
    ∃ b∈active G v,(relation G).Adj a b := by
  let H := relation G
  let N := near G v
  let I := isolates G v
  have aNear : a∈N := (Finset.mem_sdiff.mp ha).1
  have notIsolated : a∉I := (Finset.mem_sdiff.mp ha).2
  have some : ∃ b∈N,H.Adj a b := by
    by_contra! absent
    exact notIsolated (Finset.mem_filter.mpr ⟨aNear,fun b hb=>Bool.eq_false_of_not_eq_true (absent b hb)⟩)
  obtain ⟨b,bNear,link⟩ := some
  have bActive : b∉I := by
    intro inside
    have no := (Finset.mem_filter.mp inside).2 a aNear
    exact Bool.false_ne_true (no.symm.trans (H.symmetric link))
  exact ⟨b,Finset.mem_sdiff.mpr ⟨bNear,bActive⟩,link⟩

theorem multi_avoids_active_three {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬G.ContainsCycle 5)
    (size : (active G v).card=3) {x a : Fin n} (hx : x∈multiple G v) (ha : a∈active G v) :
    ¬(relation G).Adj a x := by
  classical
  let H := relation G
  let A := active G v
  let S := row G v x
  intro linked
  obtain ⟨hxE,many⟩ := Finset.mem_filter.mp hx
  obtain ⟨apart,far⟩ := outside G v x hxE
  have nearA (b : Fin n) (hb : b∈A) : b∈near G v := (Finset.mem_sdiff.mp hb).1
  have aS : a∈S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp (nearA a ha)).2,H.symmetric linked⟩
  have atMost : S.card≤2 := by
    by_contra! above
    change 3≤(row G v x).card at above
    have clean := isolate_neighbours G v avoid far apart (by omega) aS
    have lonely : a∈isolates G v := Finset.mem_filter.mpr
      ⟨nearA a ha,fun y hy=>Bool.eq_false_of_not_eq_true (clean y (Finset.mem_filter.mp hy).2)⟩
    exact (Finset.mem_sdiff.mp ha).2 lonely
  obtain ⟨b,hb,abEdge⟩ := active_neighbour G v a ha
  have ab : a≠b := fun eq=>H.loopless b (eq ▸ abEdge)
  have bS : b∈S := row_closed G v avoid hxE many aS (nearA b hb) abEdge
  obtain ⟨c,hc,cOff⟩ : ∃ c∈A,c∉S := by
    by_contra! all
    have bound := Finset.card_le_card all
    change A.card=3 at size
    omega
  obtain ⟨d,hd,cdEdge⟩ := active_neighbour G v c hc
  have cd : c≠d := fun eq=>H.loopless d (eq ▸ cdEdge)
  have dOff : d∉S := fun dS=>cOff (row_closed G v avoid hxE many dS (nearA c hc) (H.symmetric cdEdge))
  have ac : a≠c := fun eq=>cOff (eq ▸ aS)
  have bc : b≠c := fun eq=>cOff (eq ▸ bS)
  have ad : a≠d := fun eq=>dOff (eq ▸ aS)
  have bd : b≠d := fun eq=>dOff (eq ▸ bS)
  change a∈A at ha
  change b∈A at hb
  change d∈A at hd
  have included : ({a,b,c,d} : Finset (Fin n))⊆A := by simp [Finset.insert_subset_iff,ha,hb,hc,hd]
  have four : ({a,b,c,d} : Finset (Fin n)).card=4 := by simp [ab,ac,ad,bc,bd,cd]
  have over := Finset.card_le_card included
  change A.card=3 at size
  omega

#print axioms exterior_cap
#print axioms multi_avoids_active_three

set_option pp.fullNames true in
#check @row_closed
#print axioms row_closed
#print axioms single_edge_cap

end Erdos556External.C5ExteriorSingles
