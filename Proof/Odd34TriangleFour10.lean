module
import all Odd34TriangleFourRecruit10
import all Odd34TriangleFanBudget10
import all Odd34TriangleOrder10

namespace Erdos556External.Odd34TriangleFour10
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private theorem three_even {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noDetour : ¬OutsideExtension P Q) (b : Exterior P Q apart) (rich : 3≤contacts Q b.val.val) :
    G.Adj b.val.val (Q.vertex 0) ∧ G.Adj b.val.val (Q.vertex 2) ∧ G.Adj b.val.val (Q.vertex 4) := by
  classical
  let bits (i : Fin 5) := if G.Adj b.val.val (Q.vertex i) then 1 else 0
  have contactTotal : contacts Q b.val.val=bits 0+bits 1+bits 2+bits 3+bits 4 := by
    unfold contacts
    rw [Fintype.card_subtype,Finset.card_filter]
    have all : (Finset.univ : Finset (Fin 5))={0,1,2,3,4} := by decide
    simp [all,bits,Nat.add_assoc]
  rw [contactTotal] at rich
  have bitBound (i : Fin 5) : bits i≤1 := by
    unfold bits
    split <;> decide
  have notBoth (j k : Fin 5) (next : j.val+1=k.val) : bits j+bits k≤1 := by
    by_cases first : G.Adj b.val.val (Q.vertex j)
    · have last : ¬G.Adj b.val.val (Q.vertex k) := by
        intro edge
        apply ShortWindowDetours.no_lifted_extension P Q apart noDetour
        exact CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ link=>link.symm)
          (liftOutside P Q apart) b.val b.property j k next first edge
      simp [bits,first,last]
    simpa [bits,first] using bitBound k
  have a := notBoth 0 1 (by decide)
  have b' := notBoth 1 2 (by decide)
  have c := notBoth 2 3 (by decide)
  have d := notBoth 3 4 (by decide)
  have a0 := bitBound 0
  have a2 := bitBound 2
  have a4 := bitBound 4
  have exactBits : bits 0=1 ∧ bits 2=1 ∧ bits 4=1 := by omega
  simpa [bits] using exactBits

theorem outside_count {V : Type u} [Fintype V] {p q δ : Nat}
    (G : SimpleGraph V) (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (noStandard : ¬Extends P) (j : Fin (q+1))
    (B : Finset (Exterior P Q apart))
    (defines : ∀ z,z∈B ↔ G.Adj (Q.vertex j) z.val.val) :
    2*δ ≤ p+2+2*q+2*B.card := by
  classical
  let T := liftOutside P Q apart
  let node : Outside P := ⟨Q.vertex j,fun i=>apart i j⟩
  have prior := BicycleLengthBound.contacts_sparse G P noStandard (Q.vertex j) (fun i=>apart i j)
  have within := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q j
  have split := ShortWindowDetours.two_path_degree_split G P Q apart node
  have count := ShortWindowDetours.exterior_contacts G P Q apart node
  change degree G.Adj (Q.vertex j)=contacts P (Q.vertex j)+contacts Q (Q.vertex j)+
    outsideContacts T node at split
  change outsideContacts T node=Nat.card {z : Exterior P Q apart // G.Adj (Q.vertex j) z.val.val} at count
  rw [Nat.card_eq_fintype_card,Fintype.card_of_subtype B defines] at count
  have low := minimum (Q.vertex j)
  omega

set_option maxHeartbeats 0 in
private theorem route {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (x y : Exterior P Q apart) (distinct : x≠y) (x1 : G.Adj (Q.vertex 1) x.val.val)
    (links : (G.Adj x.val.val y.val.val ∧ G.Adj y.val.val (Q.vertex 2)) ∨
      (G.Adj y.val.val (Q.vertex 0) ∧ G.Adj y.val.val (Q.vertex 2) ∧ G.Adj x.val.val (Q.vertex 3))) :
    OutsideExtension P Q := by
  let extra : Fin 2→Exterior P Q apart := fun i=>[x,y][i.val]
  have extraOnce : Function.Injective extra := by
    intro i j eq
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (distinct eq)
    · exact False.elim (distinct eq.symm)
    · rfl
  rcases links with ⟨xy,y2⟩|⟨y0,y2,x3⟩
  · let order : Fin 7→Fin 7 := fun i=>[0,1,5,6,2,3,4][i.val]
    apply Odd34TriangleOrder10.realize P Q apart extra extraOnce (d:=2) (by decide) (by decide) order
      (by decide) rfl rfl
    intro i
    fin_cases i
    · exact Q.step 0
    · exact x1
    · exact xy
    · exact y2
    · exact Q.step 2
    exact Q.step 3
  let order : Fin 7→Fin 7 := fun i=>[0,6,2,1,5,3,4][i.val]
  apply Odd34TriangleOrder10.realize P Q apart extra extraOnce (d:=2) (by decide) (by decide) order
    (by decide) rfl rfl
  intro i
  fin_cases i
  · exact y0.symm
  · exact y2
  · exact (Q.step 1).symm
  · exact x1
  · exact x3
  exact Q.step 3

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+10≤4*δ)
    (stock : p+15≤2*δ) (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let Z := Exterior P Q apart
    let T := liftOutside P Q apart
    have support (h : Nat) (room : h+3≤4) :
        ∃ fan : FourRowNonconsecutive.Witnesses
          (fun (r : Fin 4) (z : Z)=>G.Adj (firstRows T h room r).val z.val.val) 2,
        let B := gapRows T h (by omega) (fan.vertices 0).val (fan.vertices 1).val
        (3≤contacts Q (fan.vertices 0).val.val ∨ 3≤contacts Q (fan.vertices 1).val.val) ∧
          (∀ U : Finset Z,(∀ z∈U,∀ r,¬G.Adj (B r).val z.val.val)→U.card≤1) := by
      obtain ⟨fan⟩ := Odd34TriangleFourRecruit10.recruit G minimum margin free P Q apart
        noStandard noDetour h room (by decide)
      let b := fan.vertices 0
      let c := fan.vertices 1
      let B := gapRows T h (by omega) b.val c.val
      let row (r : Fin 4) (z : Z) := G.Adj (B r).val z.val.val
      have budget := Odd34TriangleFanBudget10.cover G minimum margin free P Q apart
        noStandard noDetour h room fan
      let F := contacts Q b.val.val+contacts Q c.val.val+
        contacts Q (Q.vertex ⟨h+1,by omega⟩)+contacts Q (Q.vertex ⟨h+2,by omega⟩)
      change 10≤F ∧ (∀ U : Finset Z,(∀ z∈U,∀ r,¬row r z)→U.card+10≤F) at budget
      let i : Fin 5 := ⟨h+1,by omega⟩
      let j : Fin 5 := ⟨h+2,by omega⟩
      have middle : contacts Q (Q.vertex i)+contacts Q (Q.vertex j)≤5 :=
        Odd34TriangleFourRecruit10.pair_bound G free Q (Q.step ⟨h+1,by omega⟩)
      change contacts Q (Q.vertex ⟨h+1,by omega⟩)+contacts Q (Q.vertex ⟨h+2,by omega⟩)≤5 at middle
      have bcap := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
        T (ShortWindowDetours.no_lifted_extension P Q apart noDetour) b.val b.property
      have ccap := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
        T (ShortWindowDetours.no_lifted_extension P Q apart noDetour) c.val c.property
      change 2*contacts Q b.val.val≤6 at bcap
      change 2*contacts Q c.val.val≤6 at ccap
      have upper : F≤11 := by dsimp only [F]; omega
      have rich : 3≤contacts Q b.val.val ∨ 3≤contacts Q c.val.val := by
        have lower := budget.1
        dsimp only [F] at lower
        omega
      have almost (U : Finset Z) (missed : ∀ z∈U,∀ r,¬row r z) : U.card≤1 := by
        have bound := budget.2 U missed
        omega
      exact ⟨fan,rich,almost⟩
    obtain ⟨left,rich,_⟩ := support 0 (by decide)
    obtain ⟨b,b0,b2⟩ : ∃ b : Z,G.Adj b.val.val (Q.vertex 0) ∧ G.Adj b.val.val (Q.vertex 2) := by
      rcases rich with leftRich|rightRich
      · exact ⟨left.vertices 0,(three_even G P Q apart noDetour _ leftRich).1,
          (three_even G P Q apart noDetour _ leftRich).2.1⟩
      exact ⟨left.vertices 1,(three_even G P Q apart noDetour _ rightRich).1,
        (three_even G P Q apart noDetour _ rightRich).2.1⟩
    obtain ⟨right,_,almost⟩ := support 1 (by decide)
    let B := gapRows T 1 (by decide) (right.vertices 0).val (right.vertices 1).val
    let U : Finset Z := Finset.univ.filter (fun z=>G.Adj (Q.vertex 1) z.val.val)
    have near := outside_count G minimum P Q apart noStandard 1 U (fun z=>by simp [U])
    have found : ∃ x∈U,∃ r : Fin 4,G.Adj (B r).val x.val.val := by
      by_contra! missed
      have bound := almost U missed
      omega
    obtain ⟨x,hx,r,hit⟩ := found
    have x1 := (Finset.mem_filter.mp hx).2
    have finish (i : Fin 2) (edge : G.Adj (right.vertices i).val.val x.val.val) : OutsideExtension P Q := by
      let y := right.vertices i
      have diff : x≠y := fun eq=>G.irrefl (eq ▸ edge)
      have y2 : G.Adj y.val.val (Q.vertex 2) := by
        have gap := right.gap
        have possibilities : (right.first=0 ∧ right.last=2) ∨
            (right.first=0 ∧ right.last=3) ∨ (right.first=1 ∧ right.last=3) := by omega
        rcases possibilities with ⟨h02,h13⟩|⟨h02,h13⟩|⟨h02,h13⟩
        · have leftEdge := right.starts i
          rw [h02] at leftEdge
          exact False.elim (free _ _ _ x1 leftEdge edge.symm)
        · have leftEdge := right.starts i
          rw [h02] at leftEdge
          exact False.elim (free _ _ _ x1 leftEdge edge.symm)
        have leftEdge := right.starts i
        rw [h02] at leftEdge
        exact leftEdge.symm
      exact route G P Q apart x y diff x1 (Or.inl ⟨edge.symm,y2⟩)
    apply noDetour
    have possibilities : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    rcases possibilities with rfl|rfl|rfl|rfl
    · exact finish 0 hit
    · exact finish 1 hit
    · exact False.elim (free _ _ _ (Q.step 1) x1 hit)
    have diff : x≠b := fun eq=>free _ _ _ (Q.step 0) b0.symm (eq ▸ x1)
    exact route G P Q apart x b diff x1 (Or.inr ⟨b0,b2,hit.symm⟩)
  exact Or.inl (Classical.byContradiction noStandard)

#check extend
#print axioms extend
end Erdos556External.Odd34TriangleFour10
