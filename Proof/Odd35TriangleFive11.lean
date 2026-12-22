module
import all Odd35TriangleFiveShapes11

namespace Erdos556External.Odd35TriangleFive11
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35TriangleFiveShapes11 (Shape masks middle_edges)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u

private theorem realize {V : Type u} {p d : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (order : List V)
    (lo : 1≤d) (hi : d≤2) (size : order.length=5+d+1)
    (once : order.Nodup) (edges : Erdos556Splices.Chain G.Adj order)
    (first : order[0]'(by omega)=Q.vertex 0) (last : order[5+d]'(by omega)=Q.vertex 5)
    (supported : ∀ v∈order,∀ i,P.vertex i≠v) : OutsideExtension P Q := by
  let R : Path G.Adj (5+d+1) := Erdos556.IndexedPaths.ofList order ⟨once,edges⟩ size
  exact ⟨d,lo,hi,R,first,last,fun i j=>supported _ (List.getElem_mem _) i⟩

private theorem outerLeft {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (b : Exterior P Q apart)
    (b0 : G.Adj b.val.val (Q.vertex 0)) (b3 : G.Adj b.val.val (Q.vertex 3)) (chord14 : G.Adj (Q.vertex 1) (Q.vertex 4)) : OutsideExtension P Q := by
  have bFresh (i : Fin 6) : Q.vertex i≠b.val.val := fun eq=>b.property i (Subtype.ext eq)
  have qDistinct (i j : Fin 6) : Q.vertex i=Q.vertex j ↔ i=j := Q.injective.eq_iff
  let order := [Q.vertex 0, b.val.val, Q.vertex 3, Q.vertex 2, Q.vertex 1, Q.vertex 4, Q.vertex 5]
  have once : order.Nodup := by
    simp [order,List.nodup_cons,qDistinct,bFresh,fun i=>(bFresh i).symm]
  have edges : Erdos556Splices.Chain G.Adj order :=
    .cons b0.symm (.cons b3 (.cons (Q.step 2).symm (.cons (Q.step 1).symm (.cons chord14 (.cons (Q.step 4) (.single _))))))
  apply realize (d:=1) G P Q order (by decide) (by decide) rfl once edges rfl rfl
  intro v mem i
  simp only [order,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq|eq|eq|eq|eq|eq|eq <;> rw [eq]
  · exact apart i 0
  · exact b.val.property i
  · exact apart i 3
  · exact apart i 2
  · exact apart i 1
  · exact apart i 4
  exact apart i 5

private theorem outerRight {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (b : Exterior P Q apart)
    (b3 : G.Adj b.val.val (Q.vertex 3)) (b5 : G.Adj b.val.val (Q.vertex 5)) (chord24 : G.Adj (Q.vertex 2) (Q.vertex 4)) : OutsideExtension P Q := by
  have bFresh (i : Fin 6) : Q.vertex i≠b.val.val := fun eq=>b.property i (Subtype.ext eq)
  have qDistinct (i j : Fin 6) : Q.vertex i=Q.vertex j ↔ i=j := Q.injective.eq_iff
  let order := [Q.vertex 0, Q.vertex 1, Q.vertex 2, Q.vertex 4, Q.vertex 3, b.val.val, Q.vertex 5]
  have once : order.Nodup := by
    simp [order,List.nodup_cons,qDistinct,bFresh,fun i=>(bFresh i).symm]
  have edges : Erdos556Splices.Chain G.Adj order :=
    .cons (Q.step 0) (.cons (Q.step 1) (.cons chord24 (.cons (Q.step 3).symm (.cons b3.symm (.cons b5 (.single _))))))
  apply realize (d:=1) G P Q order (by decide) (by decide) rfl once edges rfl rfl
  intro v mem i
  simp only [order,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq|eq|eq|eq|eq|eq|eq <;> rw [eq]
  · exact apart i 0
  · exact apart i 1
  · exact apart i 2
  · exact apart i 4
  · exact apart i 3
  · exact b.val.property i
  exact apart i 5

private theorem finish024 {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (b x : Exterior P Q apart) (different : b.val.val≠x.val.val)
    (x1 : G.Adj (Q.vertex 1) x.val.val) (x3 : G.Adj x.val.val (Q.vertex 3)) (b2 : G.Adj b.val.val (Q.vertex 2)) (b4 : G.Adj b.val.val (Q.vertex 4)) : OutsideExtension P Q := by
  have bFresh (i : Fin 6) : Q.vertex i≠b.val.val := fun eq=>b.property i (Subtype.ext eq)
  have xFresh (i : Fin 6) : Q.vertex i≠x.val.val := fun eq=>x.property i (Subtype.ext eq)
  have qDistinct (i j : Fin 6) : Q.vertex i=Q.vertex j ↔ i=j := Q.injective.eq_iff
  let order := [Q.vertex 0, Q.vertex 1, x.val.val, Q.vertex 3, Q.vertex 2, b.val.val, Q.vertex 4, Q.vertex 5]
  have once : order.Nodup := by
    simp [order,List.nodup_cons,qDistinct,bFresh,fun i=>(bFresh i).symm,xFresh,fun i=>(xFresh i).symm,different,Ne.symm different]
  have edges : Erdos556Splices.Chain G.Adj order :=
    .cons (Q.step 0) (.cons x1 (.cons x3 (.cons (Q.step 2).symm (.cons b2.symm (.cons b4 (.cons (Q.step 4) (.single _)))))))
  apply realize (d:=2) G P Q order (by decide) (by decide) rfl once edges rfl rfl
  intro v mem i
  simp only [order,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq|eq|eq|eq|eq|eq|eq|eq <;> rw [eq]
  · exact apart i 0
  · exact apart i 1
  · exact x.val.property i
  · exact apart i 3
  · exact apart i 2
  · exact b.val.property i
  · exact apart i 4
  exact apart i 5

private theorem finish025Left {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (x : Exterior P Q apart)
    (x1 : G.Adj (Q.vertex 1) x.val.val) (x3 : G.Adj x.val.val (Q.vertex 3)) (chord24 : G.Adj (Q.vertex 2) (Q.vertex 4)) : OutsideExtension P Q := by
  have xFresh (i : Fin 6) : Q.vertex i≠x.val.val := fun eq=>x.property i (Subtype.ext eq)
  have qDistinct (i j : Fin 6) : Q.vertex i=Q.vertex j ↔ i=j := Q.injective.eq_iff
  let order := [Q.vertex 0, Q.vertex 1, x.val.val, Q.vertex 3, Q.vertex 2, Q.vertex 4, Q.vertex 5]
  have once : order.Nodup := by
    simp [order,List.nodup_cons,qDistinct,xFresh,fun i=>(xFresh i).symm]
  have edges : Erdos556Splices.Chain G.Adj order :=
    .cons (Q.step 0) (.cons x1 (.cons x3 (.cons (Q.step 2).symm (.cons chord24 (.cons (Q.step 4) (.single _))))))
  apply realize (d:=1) G P Q order (by decide) (by decide) rfl once edges rfl rfl
  intro v mem i
  simp only [order,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq|eq|eq|eq|eq|eq|eq <;> rw [eq]
  · exact apart i 0
  · exact apart i 1
  · exact x.val.property i
  · exact apart i 3
  · exact apart i 2
  · exact apart i 4
  exact apart i 5

private theorem finish025Right {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (b x : Exterior P Q apart) (different : b.val.val≠x.val.val)
    (x1 : G.Adj (Q.vertex 1) x.val.val) (x4 : G.Adj x.val.val (Q.vertex 4)) (b2 : G.Adj b.val.val (Q.vertex 2)) (b5 : G.Adj b.val.val (Q.vertex 5)) (chord24 : G.Adj (Q.vertex 2) (Q.vertex 4)) : OutsideExtension P Q := by
  have bFresh (i : Fin 6) : Q.vertex i≠b.val.val := fun eq=>b.property i (Subtype.ext eq)
  have xFresh (i : Fin 6) : Q.vertex i≠x.val.val := fun eq=>x.property i (Subtype.ext eq)
  have qDistinct (i j : Fin 6) : Q.vertex i=Q.vertex j ↔ i=j := Q.injective.eq_iff
  let order := [Q.vertex 0, Q.vertex 1, x.val.val, Q.vertex 4, Q.vertex 2, b.val.val, Q.vertex 5]
  have once : order.Nodup := by
    simp [order,List.nodup_cons,qDistinct,bFresh,fun i=>(bFresh i).symm,xFresh,fun i=>(xFresh i).symm,different,Ne.symm different]
  have edges : Erdos556Splices.Chain G.Adj order :=
    .cons (Q.step 0) (.cons x1 (.cons x4 (.cons chord24.symm (.cons b2.symm (.cons b5 (.single _))))))
  apply realize (d:=1) G P Q order (by decide) (by decide) rfl once edges rfl rfl
  intro v mem i
  simp only [order,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq|eq|eq|eq|eq|eq|eq <;> rw [eq]
  · exact apart i 0
  · exact apart i 1
  · exact x.val.property i
  · exact apart i 4
  · exact apart i 2
  · exact b.val.property i
  exact apart i 5

private theorem finish135 {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (b x : Exterior P Q apart) (different : b.val.val≠x.val.val)
    (x2 : G.Adj (Q.vertex 2) x.val.val) (x4 : G.Adj x.val.val (Q.vertex 4)) (b3 : G.Adj b.val.val (Q.vertex 3)) (b5 : G.Adj b.val.val (Q.vertex 5)) : OutsideExtension P Q := by
  have bFresh (i : Fin 6) : Q.vertex i≠b.val.val := fun eq=>b.property i (Subtype.ext eq)
  have xFresh (i : Fin 6) : Q.vertex i≠x.val.val := fun eq=>x.property i (Subtype.ext eq)
  have qDistinct (i j : Fin 6) : Q.vertex i=Q.vertex j ↔ i=j := Q.injective.eq_iff
  let order := [Q.vertex 0, Q.vertex 1, Q.vertex 2, x.val.val, Q.vertex 4, Q.vertex 3, b.val.val, Q.vertex 5]
  have once : order.Nodup := by
    simp [order,List.nodup_cons,qDistinct,bFresh,fun i=>(bFresh i).symm,xFresh,fun i=>(xFresh i).symm,different,Ne.symm different]
  have edges : Erdos556Splices.Chain G.Adj order :=
    .cons (Q.step 0) (.cons (Q.step 1) (.cons x2 (.cons x4 (.cons (Q.step 3).symm (.cons b3.symm (.cons b5 (.single _)))))))
  apply realize (d:=2) G P Q order (by decide) (by decide) rfl once edges rfl rfl
  intro v mem i
  simp only [order,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq|eq|eq|eq|eq|eq|eq|eq <;> rw [eq]
  · exact apart i 0
  · exact apart i 1
  · exact apart i 2
  · exact x.val.property i
  · exact apart i 4
  · exact apart i 3
  · exact b.val.property i
  exact apart i 5

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+11≤4*δ)
    (stock : p+14≤2*δ) (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let Z := Exterior P Q apart
    let T := liftOutside P Q apart
    let W (h : Nat) (room : h+3≤5) (r : Fin 4) (z : Z) :=
      G.Adj (firstRows T h room r).val z.val.val
    obtain ⟨fan⟩ := Odd35TriangleSmallBudget11.recruit G minimum margin free P Q apart
      noStandard noDetour 0 (by decide) (by decide)
    let b := fan.vertices 0
    let c := fan.vertices 1
    obtain ⟨richB,richC,full,_,leftDisjoint⟩ := Odd35TriangleSmallBudget11.cover G minimum
      margin free P Q apart noStandard noDetour 0 (by decide) (by decide) (by decide) fan
    have chords := middle_edges G Q free full
    have bCases := masks G P Q apart noDetour b richB
    have cCases := masks G P Q apart noDetour c richC
    have centerChoice (s : Fin 4) (center : s=2 ∨ s=3) :
        ((gapRows T 0 (by decide) b.val c.val s).val=Q.vertex ⟨s.val-1,by omega⟩) := by
      rcases center with rfl|rfl <;> rfl
    have notShared (U R : Finset (Fin 6)) (u : Shape Q b.val.val U) (r : Shape Q c.val.val R)
        (no : ∀ i j : Fin 4,i.val+1<j.val→ i.castAdd 2∈U→i.castAdd 2∈R→
          j.castAdd 2∈U→j.castAdd 2∈R→False) : False := by
      have opts (i : Fin 4) : Q.vertex (i.castAdd 2)=(firstRows T 0 (by decide) i).val :=
        congrArg Q.vertex (Fin.ext (Nat.zero_add _).symm)
      have uFirst : G.Adj b.val.val (Q.vertex (fan.first.castAdd 2)) := by
        rw [opts]
        exact (fan.starts 0).symm
      have uLast : G.Adj b.val.val (Q.vertex (fan.last.castAdd 2)) := by
        rw [opts]
        exact (fan.ends 0).symm
      have rFirst : G.Adj c.val.val (Q.vertex (fan.first.castAdd 2)) := by
        rw [opts]
        exact (fan.starts 1).symm
      have rLast : G.Adj c.val.val (Q.vertex (fan.last.castAdd 2)) := by
        rw [opts]
        exact (fan.ends 1).symm
      exact no _ _ fan.gap ((u _).mp uFirst) ((r _).mp rFirst) ((u _).mp uLast) ((r _).mp rLast)
    have findNeighbor (s : Fin 6) : ∃ x : Z,G.Adj (Q.vertex s) x.val.val := by
      let node : Outside P := ⟨Q.vertex s,fun i=>apart i s⟩
      have prior := BicycleLengthBound.contacts_sparse G P noStandard (Q.vertex s) (fun i=>apart i s)
      have within := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q s
      have split := ShortWindowDetours.two_path_degree_split G P Q apart node
      have count := ShortWindowDetours.exterior_contacts G P Q apart node
      change degree G.Adj (Q.vertex s)=contacts P (Q.vertex s)+contacts Q (Q.vertex s)+
        outsideContacts T node at split
      change outsideContacts T node=Nat.card {z : Z // G.Adj (Q.vertex s) z.val.val} at count
      rw [Nat.card_eq_fintype_card] at count
      have low := minimum (Q.vertex s)
      obtain ⟨x,edge⟩ := Fintype.card_pos_iff.mp (by omega : 0<Fintype.card {z : Z // G.Adj (Q.vertex s) z.val.val})
      exact ⟨x,edge⟩
    have shift (i j : Fin 4) (gap : i.val+1<j.val)
        (first : ∀ k : Fin 2,W 2 (by decide) i (fan.vertices k))
        (last : ∀ k : Fin 2,W 2 (by decide) j (fan.vertices k))
        (s : Fin 4) (center : s=2 ∨ s=3) :
        ∃ x : Z,G.Adj (Q.vertex ⟨s.val-1,by omega⟩) x.val.val ∧
          (G.Adj x.val.val (Q.vertex 3) ∨ G.Adj x.val.val (Q.vertex 4)) := by
      let later : FourRowNonconsecutive.Witnesses (W 2 (by decide)) 2 :=
        ⟨i,j,gap,fan.vertices,fan.distinct,first,last⟩
      obtain ⟨_,_,_,covers,_⟩ := Odd35TriangleSmallBudget11.cover G minimum margin free P Q apart
        noStandard noDetour 2 (by decide) (by decide) (by decide) later
      obtain ⟨x,edge⟩ := findNeighbor ⟨s.val-1,by omega⟩
      obtain ⟨r,adj⟩ := covers x
      have attached : G.Adj (gapRows T 0 (by decide) b.val c.val s).val x.val.val := by
        rw [centerChoice s center]
        exact edge
      have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
      rcases options with rfl|rfl|rfl|rfl
      · exact False.elim (leftDisjoint 0 s (by rcases center with rfl|rfl <;> decide) x ⟨adj,attached⟩)
      · exact False.elim (leftDisjoint 1 s (by rcases center with rfl|rfl <;> decide) x ⟨adj,attached⟩)
      · exact ⟨x,edge,Or.inl adj.symm⟩
      exact ⟨x,edge,Or.inr adj.symm⟩
    rcases bCases with A|B|C|D
    · have b0 := (A 0).mpr (by decide)
      have b2 := (A 2).mpr (by decide)
      have b4 := (A 4).mpr (by decide)
      have p14 : G.Adj (Q.vertex 1) (Q.vertex 4) := by
        rcases chords with left|right
        · exact left.1
        exact False.elim (free _ _ _ b2 b4 right.2)
      have p25 : G.Adj (Q.vertex 2) (Q.vertex 5) := by
        rcases chords with left|right
        · exact left.2
        exact False.elim (free _ _ _ b2 b4 right.2)
      have cA : Shape Q c.val.val {0,2,4} := by
        rcases cCases with yes|different|different|different
        · exact yes
        · exact False.elim (free _ _ _ ((different 2).mpr (by decide)) ((different 5).mpr (by decide)) p25)
        · exact False.elim (notShared _ _ A different (by decide))
        exact False.elim (notShared _ _ A different (by decide))
      have f2 (k : Fin 2) : W 2 (by decide) 0 (fan.vertices k) := by
        have two : k=0 ∨ k=1 := by omega
        rcases two with rfl|rfl
        · exact b2.symm
        exact ((cA 2).mpr (by decide)).symm
      have f4 (k : Fin 2) : W 2 (by decide) 2 (fan.vertices k) := by
        have two : k=0 ∨ k=1 := by omega
        rcases two with rfl|rfl
        · exact b4.symm
        exact ((cA 4).mpr (by decide)).symm
      obtain ⟨x,x1,x3|x4⟩ := shift 0 2 (by decide) f2 f4 2 (Or.inl rfl)
      · have distinct : b.val.val≠x.val.val := by
          intro eq
          exact free _ _ _ (Q.step 0) b0.symm (eq.symm ▸ x1)
        exact noDetour (finish024 G P Q apart b x distinct x1 x3 b2 b4)
      exact free _ _ _ p14 x1 x4.symm
    · have b0 := (B 0).mpr (by decide)
      have b2 := (B 2).mpr (by decide)
      have b5 := (B 5).mpr (by decide)
      have p15 : G.Adj (Q.vertex 1) (Q.vertex 5) := by
        rcases chords with left|right
        · exact False.elim (free _ _ _ b2 b5 left.2)
        exact right.1
      have p24 : G.Adj (Q.vertex 2) (Q.vertex 4) := by
        rcases chords with left|right
        · exact False.elim (free _ _ _ b2 b5 left.2)
        exact right.2
      have cB : Shape Q c.val.val {0,2,5} := by
        rcases cCases with different|yes|different|different
        · exact False.elim (free _ _ _ ((different 2).mpr (by decide)) ((different 4).mpr (by decide)) p24)
        · exact yes
        · exact False.elim (notShared _ _ B different (by decide))
        exact False.elim (free _ _ _ ((different 1).mpr (by decide)) ((different 5).mpr (by decide)) p15)
      have f2 (k : Fin 2) : W 2 (by decide) 0 (fan.vertices k) := by
        have two : k=0 ∨ k=1 := by omega
        rcases two with rfl|rfl
        · exact b2.symm
        exact ((cB 2).mpr (by decide)).symm
      have f5 (k : Fin 2) : W 2 (by decide) 3 (fan.vertices k) := by
        have two : k=0 ∨ k=1 := by omega
        rcases two with rfl|rfl
        · exact b5.symm
        exact ((cB 5).mpr (by decide)).symm
      obtain ⟨x,x1,x3|x4⟩ := shift 0 3 (by decide) f2 f5 2 (Or.inl rfl)
      · exact noDetour (finish025Left G P Q apart x x1 x3 p24)
      have distinct : b.val.val≠x.val.val := by
        intro eq
        exact free _ _ _ (Q.step 0) b0.symm (eq.symm ▸ x1)
      exact noDetour (finish025Right G P Q apart b x distinct x1 x4 b2 b5 p24)
    · rcases chords with ⟨p14,_⟩|⟨_,p24⟩
      · exact noDetour (outerLeft G P Q apart b ((C 0).mpr (by decide)) ((C 3).mpr (by decide)) p14)
      exact noDetour (outerRight G P Q apart b ((C 3).mpr (by decide)) ((C 5).mpr (by decide)) p24)
    have b1 := (D 1).mpr (by decide)
    have b3 := (D 3).mpr (by decide)
    have b5 := (D 5).mpr (by decide)
    have cD : Shape Q c.val.val {1,3,5} := by
      rcases cCases with different|different|different|yes
      · exact False.elim (notShared _ _ D different (by decide))
      · exact False.elim (notShared _ _ D different (by decide))
      · exact False.elim (notShared _ _ D different (by decide))
      exact yes
    have f3 (k : Fin 2) : W 2 (by decide) 1 (fan.vertices k) := by
      have two : k=0 ∨ k=1 := by omega
      rcases two with rfl|rfl
      · exact b3.symm
      exact ((cD 3).mpr (by decide)).symm
    have f5 (k : Fin 2) : W 2 (by decide) 3 (fan.vertices k) := by
      have two : k=0 ∨ k=1 := by omega
      rcases two with rfl|rfl
      · exact b5.symm
      exact ((cD 5).mpr (by decide)).symm
    obtain ⟨x,x2,x3|x4⟩ := shift 1 3 (by decide) f3 f5 3 (Or.inr rfl)
    · change G.Adj (Q.vertex 2) x.val.val at x2
      exact free _ _ _ x2.symm x3 (Q.step 2)
    change G.Adj (Q.vertex 2) x.val.val at x2
    have distinct : b.val.val≠x.val.val := by
      intro eq
      exact free _ _ _ (Q.step 1) b1.symm (eq.symm ▸ x2)
    exact noDetour (finish135 G P Q apart b x distinct x2 x4 b3 b5)
  exact Or.inl (Classical.byContradiction noStandard)

#print axioms extend
end Erdos556External.Odd35TriangleFive11
