module
import all Odd35TriangleSmallBudget11

namespace Erdos556External.Odd35TriangleFour11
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

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+11≤4*δ)
    (stock : p+14≤2*δ) (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let Z := Exterior P Q apart
    let T := liftOutside P Q apart
    obtain ⟨fan⟩ := Odd35TriangleSmallBudget11.recruit G minimum margin free P Q apart
      noStandard noDetour 0 (by decide) (by decide)
    let b := fan.vertices 0
    obtain ⟨richB,richC,_,_,leftDisjoint⟩ := Odd35TriangleSmallBudget11.cover G minimum margin free P Q apart
      noStandard noDetour 0 (by decide) (by decide) (by decide) fan
    have hits (i : Fin 2) : G.Adj (fan.vertices i).val.val (Q.vertex 0) ∧
        G.Adj (fan.vertices i).val.val (Q.vertex 2) ∧ G.Adj (fan.vertices i).val.val (Q.vertex 4) := by
      have options : i=0 ∨ i=1 := by omega
      rcases options with rfl|rfl
      · exact three_even G P Q apart noDetour (fan.vertices 0) richB
      exact three_even G P Q apart noDetour (fan.vertices 1) richC
    let middle : FourRowNonconsecutive.Witnesses
        (fun (r : Fin 4) (z : Z)=>G.Adj (firstRows T 1 (by decide) r).val z.val.val) 2 :=
      ⟨1,3,by decide,fan.vertices,fan.distinct,fun i=>(hits i).2.1.symm,fun i=>(hits i).2.2.symm⟩
    obtain ⟨_,_,_,coverage,_⟩ := Odd35TriangleSmallBudget11.cover G minimum margin free P Q apart
      noStandard noDetour 1 (by decide) (by decide) (by decide) middle
    have existsNeighbor : ∃ x : Z,G.Adj (Q.vertex 1) x.val.val := by
      let node : Outside P := ⟨Q.vertex 1,fun i=>apart i 1⟩
      have prior := BicycleLengthBound.contacts_sparse G P noStandard (Q.vertex 1) (fun i=>apart i 1)
      have within := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q 1
      have split := ShortWindowDetours.two_path_degree_split G P Q apart node
      have count := ShortWindowDetours.exterior_contacts G P Q apart node
      change degree G.Adj (Q.vertex 1)=contacts P (Q.vertex 1)+contacts Q (Q.vertex 1)+
        outsideContacts T node at split
      change outsideContacts T node=Nat.card {z : Z // G.Adj (Q.vertex 1) z.val.val} at count
      rw [Nat.card_eq_fintype_card] at count
      have low := minimum (Q.vertex 1)
      obtain ⟨x,edge⟩ := Fintype.card_pos_iff.mp (by omega : 0<Fintype.card {z : Z // G.Adj (Q.vertex 1) z.val.val})
      exact ⟨x,edge⟩
    obtain ⟨x,x1⟩ := existsNeighbor
    have x3 : G.Adj x.val.val (Q.vertex 3) := by
      obtain ⟨r,hit⟩ := coverage x
      have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
      rcases options with rfl|rfl|rfl|rfl
      · exact False.elim (leftDisjoint 0 2 (by decide) x ⟨hit,x1⟩)
      · exact False.elim (leftDisjoint 1 2 (by decide) x ⟨hit,x1⟩)
      · exact False.elim (leftDisjoint 3 2 (by decide) x ⟨hit,x1⟩)
      exact hit.symm
    obtain ⟨b0,b2,_⟩ := hits 0
    have different : b.val.val≠x.val.val := by
      intro eq
      exact free _ _ _ (Q.step 0) b0.symm (eq.symm ▸ x1)
    have bFresh (i : Fin 5) : Q.vertex i≠b.val.val := fun eq=>b.property i (Subtype.ext eq)
    have xFresh (i : Fin 5) : Q.vertex i≠x.val.val := fun eq=>x.property i (Subtype.ext eq)
    have once (i j : Fin 5) : Q.vertex i=Q.vertex j ↔ i=j := Q.injective.eq_iff
    let order := [Q.vertex 0,b.val.val,Q.vertex 2,Q.vertex 1,x.val.val,Q.vertex 3,Q.vertex 4]
    have distinct : order.Nodup := by
      simp [order,List.nodup_cons,once,bFresh,xFresh,fun i=>(bFresh i).symm,fun i=>(xFresh i).symm,different]
    have edges : Erdos556Splices.Chain G.Adj order :=
      .cons b0.symm (.cons b2 (.cons (Q.step 1).symm (.cons x1 (.cons x3 (.cons (Q.step 3) (.single _))))))
    let R : Path G.Adj 7 := Erdos556.IndexedPaths.ofList order ⟨distinct,edges⟩ rfl
    apply noDetour
    refine ⟨2,by decide,by decide,R,rfl,rfl,?_⟩
    intro i j
    have supported : R.vertex j∈order := List.getElem_mem _
    simp only [order,List.mem_cons,List.not_mem_nil,or_false] at supported
    rcases supported with eq|eq|eq|eq|eq|eq|eq <;> rw [eq]
    · exact apart i 0
    · exact b.val.property i
    · exact apart i 2
    · exact apart i 1
    · exact x.val.property i
    · exact apart i 3
    exact apart i 4
  exact Or.inl (Classical.byContradiction noStandard)

#print axioms extend
end Erdos556External.Odd35TriangleFour11
