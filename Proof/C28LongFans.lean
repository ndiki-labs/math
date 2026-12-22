module
public meta import Lean.PrivateName
import all Odd26LongDetoursBlock
import all C28LongContactGeometry
import all Odd32FanBlockBudget
import all Odd32FanCarriers
import all Odd32OddFanCoverage
import all Erdos556External.Even47DetourIncidence
import all Erdos556External.FourBlockSelectionExact
import all OddDetourWitnessBounds
import all OddWindowMissingCharges

namespace Erdos556External.C28LongFans

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Even47DetourIncidence
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "c28PairCarrier%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd32FanCarriers name.getId))


open Odd26LongDetoursBlock (contactCap parityCredit)

def contactLimit (p a : Nat) : Nat :=
  if a=4 ∧ p≤25 then 20 else contactCap p a

macro "averageCredit%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd26LongDetoursBlock
    `Erdos556External.Odd26LongDetoursBlock.pair_average_credit))

/-- Once the exterior fan has been recruited, only its own degree budget
is needed. The independent recruitment bound may use a different ordering
of the detour. -/
theorem exclude {V : Type u} [Fintype V] {p q δ a : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (pLong : 17≤p) (long : 7≤q) (h : Nat) (room : h+3≤q)
    (low : 4≤a) (high : a≤6)
    (secondMargin : contactLimit p a+a*((q+2)/2)+Fintype.card V<a*δ+p+q+2+a)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q)
    (fan : FourRowNonconsecutive.Witnesses
      (fun (r : Fin 4) (z : Exterior P Q apart)=>
        G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val) a) :
    False := by
  classical
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let W := firstRows T h room
  have noLift : ¬Extends T := ShortWindowDetours.no_lifted_extension P Q apart noDetour
  have order := split_order G P Q apart
  let v (r : Fin a) := (fan.vertices r).val.val
  let CP (r : Fin a) := contacts P (v r)
  let CQ (r : Fin a) := contacts Q (v r)
  let CZ (r : Fin a) := outsideContacts T (fan.vertices r).val
  have distinct : Function.Injective v :=
    fun _ _ same=>fan.distinct (Subtype.ext (Subtype.ext same))
  have third (i j : Fin a) (different : i≠j) : ∃ k : Fin a,k≠i ∧ k≠j := by
    by_contra! missing
    have contain : (Finset.univ : Finset (Fin a))⊆({i,j} : Finset (Fin a)) := by
      intro k _
      simp only [Finset.mem_insert,Finset.mem_singleton]
      by_cases equal : k=i
      · exact Or.inl equal
      exact Or.inr (missing k equal)
    have count := Finset.card_le_card contain
    rw [Finset.card_univ,Fintype.card_fin,Finset.card_pair different] at count
    omega
  have anchorDiff : (W fan.first).val≠(W fan.last).val := by
    intro equal
    have atIndex := T.injective (Subtype.ext equal)
    change (⟨h+fan.first.val,_⟩ : Fin (q+1))=⟨h+fan.last.val,_⟩ at atIndex
    have same := congrArg Fin.val atIndex
    have gap := fan.gap
    simp only at same
    omega
  have pPair (i j : Fin a) (different : i≠j) : CP i+CP j≤(p+2)/2 := by
    obtain ⟨k,ki,kj⟩ := third i j different
    exact Odd32FanCarriers.bound G P (v i) (v j) (v k) (W fan.first).val (W fan.last).val
      pLong noStandard (fan.vertices i).val.property (fan.vertices j).val.property
      (fan.vertices k).val.property (W fan.first).property (W fan.last).property
      (fun eq=>different (distinct eq)) (fun eq=>ki (distinct eq).symm)
      (fun eq=>kj (distinct eq).symm) anchorDiff
      (fan.starts i).symm (fan.starts j).symm (fan.starts k).symm
      (fan.ends i).symm (fan.ends j).symm (fan.ends k).symm
  have oldP : (∑ r : Fin a,CP r)+parityCredit p a≤a*((p+2)/2)/2 :=
    (averageCredit%) low high CP pPair
  have blockP (four : a=4) :
      (∑ r : Fin a,CP r)≤5*((p+6)/6) ∧ (p≤25 → (∑ r : Fin a,CP r)≤20) := by
    subst a
    have free (i : Fin (p+1)) (j : Fin 4) : P.vertex i≠v j :=
      (fan.vertices j).val.property i
    have carrier (i j : Fin 4) (different : i≠j) (ip jp : Fin (p+1))
        (lo : ip.val + 2 ≤ jp.val) (hi : jp.val ≤ ip.val + 5) :
        ¬(G.Adj (v i) (P.vertex ip) ∧ G.Adj (v j) (P.vertex jp)) := by
      intro cross
      obtain ⟨k,ki,kj⟩ := third i j different
      exact (c28PairCarrier% Erdos556External.Odd32FanCarriers.forward)
        G P (v i) (v j) (v k) (W fan.first).val (W fan.last).val
        noStandard (fan.vertices i).val.property (fan.vertices j).val.property
        (fan.vertices k).val.property (W fan.first).property (W fan.last).property
        (fun eq=>different (distinct eq)) (fun eq=>ki (distinct eq).symm)
        (fun eq=>kj (distinct eq).symm) anchorDiff
        (G.ne_of_adj (fan.ends i).symm) (G.ne_of_adj (fan.starts j).symm)
        (G.ne_of_adj (fan.starts k).symm)
        (fan.starts i).symm (fan.ends j).symm (fan.starts j) (fan.starts k)
        (fan.ends k).symm ip jp lo hi cross.1 cross.2
    exact ⟨Odd32FanBlockBudget.bound G P v free noStandard carrier,
      fun roof=>C28LongContactGeometry.bound G P v roof free noStandard carrier⟩
  have oldBound : (∑ r : Fin a,CP r)≤contactCap p a := by
    by_cases four : a=4
    · rw [contactCap,ite_eq_left four]
      exact le_min (blockP four).1 (by omega)
    rw [contactCap,ite_eq_right four]
    omega
  have boundP : (∑ r : Fin a,CP r)≤contactLimit p a := by
    by_cases use : a=4 ∧ p≤25
    · rw [contactLimit,ite_eq_left use]
      exact (blockP use.1).2 use.2
    simpa only [contactLimit,ite_eq_right use] using oldBound
  have qEach (r : Fin a) : CQ r≤(q+2)/2 := by
    have sparse := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift (fan.vertices r).val (fan.vertices r).property
    change 2*CQ r≤q+2 at sparse
    omega
  have boundQ : (∑ r : Fin a,CQ r)≤a*((q+2)/2) := by
    have count := Finset.sum_le_sum (fun r (_ : r∈(Finset.univ : Finset (Fin a)))=>qEach r)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] using count
  have disjoint (i j : Fin a) (different : i≠j) (z : Z) :
      ¬(G.Adj (v i) z.val.val ∧ G.Adj (v j) z.val.val) := by
    rintro ⟨one,two⟩
    have gap := fan.gap
    have ki := fan.first.isLt
    have kj := fan.last.isLt
    exact noLift (CommonNeighborExtension.via_common (edge := outsideEdge P)
      (fun _ _ edge=>edge.symm) (fun _ edge=>G.irrefl edge) T
      (fan.vertices i).val (fan.vertices j).val z.val
      (fun same=>different (fan.distinct (Subtype.ext same)))
      (fan.vertices i).property (fan.vertices j).property z.property one two.symm
      ⟨h+fan.first.val,by omega⟩ ⟨h+fan.last.val,by omega⟩
      (by change h+fan.first.val+2≤h+fan.last.val;omega)
      (by change h+fan.last.val≤h+fan.first.val+3;omega)
      (fan.starts i).symm (fan.ends j).symm)
  let D := Σ r : Fin a,{z : Z // G.Adj (v r) z.val.val}
  let forget (u : D) : Z := u.2.val
  have injection : Function.Injective forget := by
    rintro ⟨i,x⟩ ⟨j,y⟩ same
    change x.val=y.val at same
    by_cases index : i=j
    · subst j
      have equal : x=y := Subtype.ext same
      cases equal
      rfl
    · exact False.elim (disjoint i j index x.val ⟨x.property,same.symm ▸ y.property⟩)
  have ident (r : Fin a) : CZ r=Fintype.card {z : Z // G.Adj (v r) z.val.val} :=
    (ShortWindowDetours.exterior_contacts G P Q apart (fan.vertices r).val).trans Nat.card_eq_fintype_card
  have countD : Fintype.card D=∑ r : Fin a,CZ r := by
    simp only [D,Fintype.card_sigma,ident]
  have boundZ : (∑ r : Fin a,CZ r)≤Fintype.card Z := by
    rw [←countD]
    exact Fintype.card_le_of_injective forget injection
  let i : Fin (q+1) := ⟨h+fan.first.val,by have hi:=fan.first.isLt;omega⟩
  let j : Fin (q+1) := ⟨h+fan.last.val,by have hj:=fan.last.isLt;omega⟩
  have gap : i.val+2=j.val ∨ i.val+3=j.val := by
    have close := fan.gap
    change h+fan.first.val+2=h+fan.last.val ∨ h+fan.first.val+3=h+fan.last.val
    omega
  have boundZ_gap_two (gap2 : i.val+2=j.val) :
      (∑ r : Fin a,CZ r)+a≤Fintype.card Z := by
    have independent (r s : Fin a) : ¬G.Adj (v r) (v s) := by
      intro edge
      have different : r≠s := by
        intro same
        subst s
        exact G.irrefl edge
      exact noLift (OddDetourWitnessBounds.two_vertices T
        (fan.vertices r).val (fan.vertices s).val
        (fun same=>different (fan.distinct (Subtype.ext same)))
        (fan.vertices r).property (fan.vertices s).property i j gap2
        (fan.starts r) edge (fan.ends s).symm)
    have avoids (x : D) (k : Fin a) : forget x≠fan.vertices k := by
      rcases x with ⟨r,z⟩
      intro equal
      change z.val=fan.vertices k at equal
      have adjacent := z.property
      rw [equal] at adjacent
      exact independent r k adjacent
    let packing : D ⊕ Fin a → Z := Sum.elim forget fan.vertices
    have distinctPacking : Function.Injective packing := by
      intro x y same
      rcases x with x|x <;> rcases y with y|y
      · exact congrArg Sum.inl (injection same)
      · exact False.elim (avoids x y same)
      · exact False.elim (avoids y x same.symm)
      exact congrArg Sum.inr (fan.distinct same)
    simpa only [Fintype.card_sum,Fintype.card_fin,countD] using
      Fintype.card_le_of_injective packing distinctPacking
  have boundQ_gap_three (even : q%2=0) (gap3 : i.val+3=j.val) :
      (∑ r : Fin a,CQ r)≤a*(q/2) := by
    have each (r : Fin a) : CQ r≤q/2 := by
      by_cases odd : i.val%2=1
      · exact OddDetourWitnessBounds.contacts_at_odd_anchor (fun _ _ e=>e.symm)
          T noLift (fan.vertices r).val (fan.vertices r).property even i odd (fan.starts r).symm
      exact OddDetourWitnessBounds.contacts_at_odd_anchor (fun _ _ e=>e.symm)
        T noLift (fan.vertices r).val (fan.vertices r).property even j (by omega) (fan.ends r).symm
    have sum := Finset.sum_le_sum (fun r (_ : r∈(Finset.univ : Finset (Fin a)))=>each r)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] using sum
  have degrees (r : Fin a) : δ≤CP r+CQ r+CZ r := by
    change δ≤contacts P (v r)+contacts Q (v r)+outsideContacts T (fan.vertices r).val
    rw [←ShortWindowDetours.two_path_degree_split G P Q apart (fan.vertices r).val]
    exact minimum (v r)
  have all := Finset.sum_le_sum (fun r (_ : r∈(Finset.univ : Finset (Fin a)))=>degrees r)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Finset.sum_add_distrib] at all
  change Fintype.card V=p+q+2+Fintype.card Z at order
  rcases gap with two|three
  · have saved := boundZ_gap_two two
    omega
  by_cases even : q%2=0
  · have saved := boundQ_gap_three even three
    have halves : (q+2)/2=q/2+1 := by omega
    rw [halves,Nat.mul_add,Nat.mul_one] at secondMargin
    omega
  let full (r : Fin a) : Prop := (q+2)/2≤CQ r
  let Full : Finset (Fin a) := Finset.univ.filter full
  let Rest : Finset (Fin a) := Finset.univ.filter (fun r=>¬full r)
  have coverCount : Full.card+Rest.card=a := by
    simpa only [Full,Rest,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin a))) full)
  have qCredit (r : Fin a) : CQ r+(if full r then 0 else 1)≤(q+2)/2 := by
    have upper := qEach r
    by_cases yes : full r
    · simpa [yes] using upper
    have low : ¬(q+2)/2≤CQ r := yes
    simp only [ite_eq_right yes]
    omega
  have restCount : (∑ r : Fin a,if full r then 0 else 1)=Rest.card := by
    dsimp only [Rest]
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro r _
    by_cases yes : full r <;> simp [yes]
  have newQ : (∑ r : Fin a,CQ r)+Rest.card≤a*((q+2)/2) := by
    have sum := Finset.sum_le_sum (fun r (_ : r∈(Finset.univ : Finset (Fin a)))=>qCredit r)
    simpa only [Finset.sum_add_distrib,restCount,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,Nat.nsmul_eq_mul] using sum
  have separates (r s : Fin a) (rich : full r) : ¬G.Adj (v r) (v s) := by
    intro adjacent
    have ne : r≠s := fun equal=>G.irrefl (equal ▸ adjacent)
    let H := GraphPathComponents.outsideGraph G P
    let x := (fan.vertices r).val
    let y := (fan.vertices s).val
    have wideGap := Odd32OddFanCoverage.widened_pair H T noLift (fan.vertices r).property long (by omega)
      (by exact rich) i j three (fan.starts r).symm (fan.ends r).symm
    rcases wideGap with ⟨k,exactGap,link⟩|⟨k,exactGap,link⟩
    · exact noLift (OddDetourWitnessBounds.two_vertices T x y
        (fun same=>ne (fan.distinct (Subtype.ext same))) (fan.vertices r).property
        (fan.vertices s).property k i exactGap link.symm adjacent (fan.starts s).symm)
    exact noLift (OddDetourWitnessBounds.two_vertices T y x
      (fun same=>ne (fan.distinct ((Subtype.ext same).symm))) (fan.vertices s).property
      (fan.vertices r).property j k exactGap (fan.ends s) adjacent.symm link)
  let injectNew : D ⊕ ↥Full → Z := Sum.elim forget (fun i=>fan.vertices i.val)
  have escapes (x : D) (k : ↥Full) : forget x≠fan.vertices k.val := by
    rcases x with ⟨r,z⟩
    intro equal
    change z.val=fan.vertices k.val at equal
    have adjacent := z.property
    rw [equal] at adjacent
    exact separates k.val r (Finset.mem_filter.mp k.property).2 adjacent.symm
  have once : Function.Injective injectNew := by
    rintro (a|a) (b|b) eq
    · exact congrArg Sum.inl (injection eq)
    · exact False.elim (escapes a b eq)
    · exact False.elim (escapes b a eq.symm)
    exact congrArg Sum.inr (Subtype.ext (fan.distinct eq))
  have newZ : (∑ r : Fin a,CZ r)+Full.card≤Fintype.card Z := by
    simpa only [Fintype.card_sum,Fintype.card_coe,countD] using
      Fintype.card_le_of_injective injectNew once
  omega

theorem exclude_five {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 21≤δ) (density : Fintype.card V+3≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (pLo : 23≤p) (pHi : p≤25) (qLo : 7≤q) (qHi : q≤9) (h : Nat) (room : h+3≤q)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q)
    (fan : FourRowNonconsecutive.Witnesses
      (fun (r : Fin 4) (z : Exterior P Q apart)=>
        G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val) 5) : False := by
  apply exclude G minimum P Q apart (by omega) qLo h room (by decide) (by decide) _
    noStandard noDetour fan
  simp only [contactLimit,contactCap,show ¬(5:Nat)=4 by decide,false_and,ite_false]
  omega

theorem exclude_four {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (density : Fintype.card V+3≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (pLo : 23≤p) (pHi : p≤25) (qLo : 7≤q) (qHi : q≤p-16) (h : Nat) (room : h+3≤q)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q)
    (fan : FourRowNonconsecutive.Witnesses
      (fun (r : Fin 4) (z : Exterior P Q apart)=>
        G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val) 4) : False := by
  apply exclude G minimum P Q apart (by omega) qLo h room (by decide) (by decide) _
    noStandard noDetour fan
  simp only [contactLimit, pHi, true_and, ite_true]
  omega

#print axioms exclude
#print axioms exclude_five
#print axioms exclude_four
end Erdos556External.C28LongFans
