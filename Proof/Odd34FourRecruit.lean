module
public meta import Lean.PrivateName
import all Odd34FiveLineCharge
import all Odd35FourLift

namespace Erdos556External.Odd34FourRecruit

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Even47DetourIncidence Odd35FourLift
open scoped Classical
set_option autoImplicit false
universe u

macro "vanishingFour34Fact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

def Shared {V : Type u} {p : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (i j : Fin 5) (b c : Exterior P Q apart) : Prop :=
  b≠c ∧ G.Adj (Q.vertex i) b.val.val ∧ G.Adj (Q.vertex j) b.val.val ∧
    G.Adj (Q.vertex i) c.val.val ∧ G.Adj (Q.vertex j) c.val.val

theorem recruit {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+12≤4*δ) (stock : 42≤δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    ∃ i j : Fin 5,i.val+1<j.val ∧ ∃ b c : Exterior P Q apart,Shared i j b c := by
  classical
  by_contra absent
  apply Odd34FiveLineCharge.impossible G minimum margin stock (by decide : 4≤6) P Q apart standard id
    (fun _ _ same=>same)
  intro i j ordered b c bi bj ci cj
  change i.val<j.val at ordered
  by_contra different
  by_cases gap : i.val+1<j.val
  · exact absent ⟨i,j,gap,b,c,different,bi,bj,ci,cj⟩
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  exact noLift (CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ edge=>edge.symm)
    (liftOutside P Q apart) b.val b.property i j (by omega) bi.symm bj.symm)

private theorem noCommon {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q) (b z : Exterior P Q apart)
    (first : G.Adj (Q.vertex 0) b.val.val) (last : G.Adj (Q.vertex 4) b.val.val)
    (near : G.Adj b.val.val z.val.val) (i : Fin 5) (lo : 1 ≤ i.val) (hi : i.val ≤ 3)
    (hit : G.Adj (Q.vertex i) z.val.val) : False := by
  let E (k : Fin 2) : Exterior P Q apart := if k=0 then b else z
  have distinct : b≠z := fun same=>G.irrefl (same ▸ near)
  have inj : Function.Injective E := by
    intro r s same
    fin_cases r <;> fin_cases s <;> simp_all [E,distinct,distinct.symm]
  have options : i=1 ∨ i=2 ∨ i=3 := by omega
  apply detour
  rcases options with rfl|rfl|rfl
  · let f (k : Fin 7) : Fin 7 := ([0,5,6,1,2,3,4] : List (Fin 7))[k.val]?.getD 0
    apply lift E inj (d:=2) f (by decide +kernel) (by decide) (by decide) rfl rfl
    intro k
    fin_cases k
    · exact first
    · exact near
    · exact hit.symm
    · exact Q.step 1
    · exact Q.step 2
    exact Q.step 3
  · let f (k : Fin 6) : Fin 7 := ([0,5,6,2,3,4] : List (Fin 7))[k.val]?.getD 0
    apply lift E inj (d:=1) f (by decide +kernel) (by decide) (by decide) rfl rfl
    intro k
    fin_cases k
    · exact first
    · exact near
    · exact hit.symm
    · exact Q.step 2
    exact Q.step 3
  · let f (k : Fin 7) : Fin 7 := ([0,1,2,3,6,5,4] : List (Fin 7))[k.val]?.getD 0
    apply lift E inj (d:=2) f (by decide +kernel) (by decide) (by decide) rfl rfl
    intro k
    fin_cases k
    · exact Q.step 0
    · exact Q.step 1
    · exact Q.step 2
    · exact hit
    · exact near.symm
    exact last.symm

theorem remove_last_case {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+12≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) (b : Exterior P Q apart)
    (first : G.Adj (Q.vertex 0) b.val.val) (last : G.Adj (Q.vertex 4) b.val.val)
    (stockB : contacts Q b.val.val≤2) (stockTwo : contacts Q (Q.vertex 2)≤2)
    (noSecond : ∀ z w : Exterior P Q apart,Shared 1 3 z w → False) : False := by
  classical
  let Z := Exterior P Q apart
  let E (_ : Fin 1) : Z := b
  have E_inj : Function.Injective E := fun _ _ _=>Subsingleton.elim _ _
  let code (k : Fin 5) : Fin 6 := ([5,0,1,2,3] : List (Fin 6))[k.val]?.getD 0
  have code_inj : Function.Injective code := by decide +kernel
  have edges (i : Fin 4) : G.Adj (label E (code i.castSucc)) (label E (code i.succ)) := by
    fin_cases i
    · exact first.symm
    · exact Q.step 0
    · exact Q.step 1
    exact Q.step 2
  let carrier : Path G.Adj 5 := ⟨label E∘code,(label_inj E E_inj).comp code_inj,edges⟩
  have avoids (i : Fin (p+1)) (j : Fin 6) : P.vertex i≠label E j := by
    refine Fin.addCases (m:=5) (n:=1) ?_ ?_ j
    · intro a
      rw [label,Fin.append_left]
      exact apart i a
    intro a
    rw [extra_label]
    exact (E a).val.property i
  let select (i : Fin 4) : Fin 5 := ([2,3,4,0] : List (Fin 5))[i.val]?.getD 0
  have select_inj : Function.Injective select := by decide +kernel
  let B (i : Fin 4) : Outside P := ⟨carrier.vertex (select i),fun j=>avoids j (code (select i))⟩
  have pBound : fourSum (fun i=>contacts P (B i).val)≤p+5 := by
    exact (vanishingFour34Fact% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ (edge : G.Adj _ _)=>edge.symm) P carrier
      (fun j i=>avoids j (code i)) standard (fun i=>(B i).val) select select_inj (fun _=>rfl)
  have qOne := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q 1
  have qThree := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q 3
  have qBound : fourSum (fun i=>contacts Q (B i).val)≤12 := by
    change contacts Q (Q.vertex 1)+contacts Q (Q.vertex 2)+contacts Q (Q.vertex 3)+contacts Q b.val.val≤12
    omega
  let test (i : Fin 4) (z : Z) := G.Adj (B i).val z.val.val
  let S (i : Fin 4) : Finset Z := Finset.univ.filter (test i)
  have physical (i : Fin 4) : Fintype.card {z : Z // test i z}=(S i).card :=
    (fanFact% Erdos556External.TwoPathExtension.filter_card) _
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  have forbidNext (z : Z) (i j : Fin 5) (next : i.val+1=j.val)
      (x : G.Adj (Q.vertex i) z.val.val) (y : G.Adj (Q.vertex j) z.val.val) : False :=
    noLift (CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ edge=>edge.symm)
      (liftOutside P Q apart) z.val z.property i j next x.symm y.symm)
  have noJoint (i j : Fin 4) (increasing : i.val<j.val) (notGap : ¬(i=0 ∧ j=2))
      (z : Z) (left : test i z) (right : test j z) : False := by
    fin_cases i <;> fin_cases j <;>
      first | contradiction | exact notGap ⟨rfl,rfl⟩ |
        exact forbidNext z 1 2 (by decide) left right |
        exact forbidNext z 2 3 (by decide) left right |
        exact noCommon G P Q apart detour b z first last right 1 (by decide) (by decide) left |
        exact noCommon G P Q apart detour b z first last right 2 (by decide) (by decide) left |
        exact noCommon G P Q apart detour b z first last right 3 (by decide) (by decide) left |
        simp at increasing
  have gapBound : (S 0∩S 2).card≤1 := by
    apply Finset.card_le_one.mpr
    intro z hz w hw
    by_contra ne
    obtain ⟨zb,zd⟩ := Finset.mem_inter.mp hz
    obtain ⟨wb,wd⟩ := Finset.mem_inter.mp hw
    exact noSecond z w ⟨ne,(Finset.mem_filter.mp zb).2,(Finset.mem_filter.mp zd).2,
      (Finset.mem_filter.mp wb).2,(Finset.mem_filter.mp wd).2⟩
  have zero (i j : Fin 4) (increasing : i.val<j.val) (notGap : ¬(i=0 ∧ j=2)) :
      (S i∩S j).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z mem
    obtain ⟨x,y⟩ := Finset.mem_inter.mp mem
    exact noJoint i j increasing notGap z (Finset.mem_filter.mp x).2 (Finset.mem_filter.mp y).2
  have z01 := zero 0 1 (by decide) (by decide)
  have z03 := zero 0 3 (by decide) (by decide)
  have z12 := zero 1 2 (by decide) (by decide)
  have z13 := zero 1 3 (by decide) (by decide)
  have z23 := zero 2 3 (by decide) (by decide)
  let neighbors := (Finset.univ : Finset (Fin 5)).filter (fun i=>G.Adj b.val.val (Q.vertex i))
  have contains : ({0,4}:Finset (Fin 5))⊆neighbors := by
    intro i mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,first.symm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,last.symm⟩
  have size : neighbors.card=contacts Q b.val.val := (Fintype.card_subtype _).symm
  have exactNeighbors : ({0,4}:Finset (Fin 5))=neighbors :=
    Finset.eq_of_subset_of_card_le contains (by change neighbors.card≤2;omega)
  have missesInterior (i : Fin 5) (inside : 1 ≤ i.val ∧ i.val≤3) :
      ¬G.Adj (Q.vertex i) b.val.val := by
    intro hit
    have mem : i∈neighbors := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit.symm⟩
    rw [←exactNeighbors] at mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl <;> omega
  have missesRows (i : Fin 4) : ¬test i b := by
    fin_cases i
    · exact missesInterior 1 (by decide)
    · exact missesInterior 2 (by decide)
    · exact missesInterior 3 (by decide)
    exact fun hit=>G.irrefl hit
  have unionBound : (((S 0∪S 1)∪S 2)∪S 3).card+1≤Fintype.card Z := by
    have sub : ((S 0∪S 1)∪S 2)∪S 3⊆(Finset.univ : Finset Z).erase b := by
      intro z mem
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      intro eq
      subst z
      simp only [Finset.mem_union] at mem
      rcases mem with ((h|h)|h)|h
      · exact missesRows 0 (Finset.mem_filter.mp h).2
      · exact missesRows 1 (Finset.mem_filter.mp h).2
      · exact missesRows 2 (Finset.mem_filter.mp h).2
      exact missesRows 3 (Finset.mem_filter.mp h).2
    have count := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ] at count
    have pos : 0<Fintype.card Z := Fintype.card_pos_iff.mpr ⟨b⟩
    omega
  have ledger := (fanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
  have counted := four_split G minimum P Q apart B
  simp only [fourSum] at counted
  rw [exterior_rows G P Q apart B 0,exterior_rows G P Q apart B 1,
    exterior_rows G P Q apart B 2,exterior_rows G P Q apart B 3] at counted
  change 4*δ≤fourSum (fun i=>contacts P (B i).val)+fourSum (fun i=>contacts Q (B i).val)+
    (Fintype.card {z : Z // test 0 z}+Fintype.card {z : Z // test 1 z}+
      Fintype.card {z : Z // test 2 z}+Fintype.card {z : Z // test 3 z}) at counted
  rw [physical 0,physical 1,physical 2,physical 3] at counted
  have order := split_order G P Q apart
  change Fintype.card V=p+6+Fintype.card Z at order
  omega

#print axioms recruit
#print axioms remove_last_case
end Erdos556External.Odd34FourRecruit
