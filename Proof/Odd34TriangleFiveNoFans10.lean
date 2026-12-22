module
import all Odd34TriangleFiveProfiles10

namespace Erdos556External.Odd34TriangleFiveNoFans10

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd34TriangleFiveProfiles10 (slot targetFlag score matrix)
open scoped Classical
set_option autoImplicit false
universe u

private theorem route {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (b x : Exterior P Q apart) (different : b.val.val≠x.val.val)
    (cross : ∀ i j : Fin 6,G.Adj (Q.vertex i) (Q.vertex j)↔i.val%2≠j.val%2)
    (i j : Fin 6) (iCase : i=2 ∨ i=4) (jCase : j=3 ∨ j=5)
    (b0 : G.Adj b.val.val (Q.vertex 0)) (bi : G.Adj b.val.val (Q.vertex i))
    (x1 : G.Adj x.val.val (Q.vertex 1)) (xj : G.Adj x.val.val (Q.vertex j)) :
    OutsideExtension P Q := by
  have bFresh (k : Fin 6) : Q.vertex k≠b.val.val := fun eq=>b.property k (Subtype.ext eq)
  have xFresh (k : Fin 6) : Q.vertex k≠x.val.val := fun eq=>x.property k (Subtype.ext eq)
  have qDistinct (a b : Fin 6) : Q.vertex a=Q.vertex b ↔ a=b := Q.injective.eq_iff
  rcases iCase with rfl|rfl <;> rcases jCase with rfl|rfl
  · let order := [Q.vertex 0, b.val.val, Q.vertex 2, Q.vertex 1, x.val.val, Q.vertex 3, Q.vertex 4, Q.vertex 5]
    have once : order.Nodup := by
      simp [order,List.nodup_cons,qDistinct,bFresh,xFresh,fun i=>(bFresh i).symm,fun i=>(xFresh i).symm,different,Ne.symm different]
    have edges : Erdos556Splices.Chain G.Adj order := (.cons ((b0).symm) (.cons (bi) (.cons (((cross 2 1).mpr (by decide))) (.cons ((x1).symm) (.cons (xj) (.cons (((cross 3 4).mpr (by decide))) (.cons (((cross 4 5).mpr (by decide))) (.single _))))))))
    let R : Path G.Adj 8 := Erdos556.IndexedPaths.ofList order ⟨once,edges⟩ rfl
    refine ⟨2,by decide,by decide,R,rfl,rfl,?_⟩
    intro i j
    have member : R.vertex j∈order := List.getElem_mem _
    simp only [order,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with eq|eq|eq|eq|eq|eq|eq|eq <;> rw [eq]
    · exact apart i 0
    · exact b.val.property i
    · exact apart i 2
    · exact apart i 1
    · exact x.val.property i
    · exact apart i 3
    · exact apart i 4
    · exact apart i 5
  · let order := [Q.vertex 0, b.val.val, Q.vertex 2, Q.vertex 3, Q.vertex 4, Q.vertex 1, x.val.val, Q.vertex 5]
    have once : order.Nodup := by
      simp [order,List.nodup_cons,qDistinct,bFresh,xFresh,fun i=>(bFresh i).symm,fun i=>(xFresh i).symm,different,Ne.symm different]
    have edges : Erdos556Splices.Chain G.Adj order := (.cons ((b0).symm) (.cons (bi) (.cons (((cross 2 3).mpr (by decide))) (.cons (((cross 3 4).mpr (by decide))) (.cons (((cross 4 1).mpr (by decide))) (.cons ((x1).symm) (.cons (xj) (.single _))))))))
    let R : Path G.Adj 8 := Erdos556.IndexedPaths.ofList order ⟨once,edges⟩ rfl
    refine ⟨2,by decide,by decide,R,rfl,rfl,?_⟩
    intro i j
    have member : R.vertex j∈order := List.getElem_mem _
    simp only [order,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with eq|eq|eq|eq|eq|eq|eq|eq <;> rw [eq]
    · exact apart i 0
    · exact b.val.property i
    · exact apart i 2
    · exact apart i 3
    · exact apart i 4
    · exact apart i 1
    · exact x.val.property i
    · exact apart i 5
  · let order := [Q.vertex 0, b.val.val, Q.vertex 4, Q.vertex 1, x.val.val, Q.vertex 3, Q.vertex 2, Q.vertex 5]
    have once : order.Nodup := by
      simp [order,List.nodup_cons,qDistinct,bFresh,xFresh,fun i=>(bFresh i).symm,fun i=>(xFresh i).symm,different,Ne.symm different]
    have edges : Erdos556Splices.Chain G.Adj order := (.cons ((b0).symm) (.cons (bi) (.cons (((cross 4 1).mpr (by decide))) (.cons ((x1).symm) (.cons (xj) (.cons (((cross 3 2).mpr (by decide))) (.cons (((cross 2 5).mpr (by decide))) (.single _))))))))
    let R : Path G.Adj 8 := Erdos556.IndexedPaths.ofList order ⟨once,edges⟩ rfl
    refine ⟨2,by decide,by decide,R,rfl,rfl,?_⟩
    intro i j
    have member : R.vertex j∈order := List.getElem_mem _
    simp only [order,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with eq|eq|eq|eq|eq|eq|eq|eq <;> rw [eq]
    · exact apart i 0
    · exact b.val.property i
    · exact apart i 4
    · exact apart i 1
    · exact x.val.property i
    · exact apart i 3
    · exact apart i 2
    · exact apart i 5
  · let order := [Q.vertex 0, b.val.val, Q.vertex 4, Q.vertex 3, Q.vertex 2, Q.vertex 1, x.val.val, Q.vertex 5]
    have once : order.Nodup := by
      simp [order,List.nodup_cons,qDistinct,bFresh,xFresh,fun i=>(bFresh i).symm,fun i=>(xFresh i).symm,different,Ne.symm different]
    have edges : Erdos556Splices.Chain G.Adj order := (.cons ((b0).symm) (.cons (bi) (.cons (((cross 4 3).mpr (by decide))) (.cons (((cross 3 2).mpr (by decide))) (.cons (((cross 2 1).mpr (by decide))) (.cons ((x1).symm) (.cons (xj) (.single _))))))))
    let R : Path G.Adj 8 := Erdos556.IndexedPaths.ofList order ⟨once,edges⟩ rfl
    refine ⟨2,by decide,by decide,R,rfl,rfl,?_⟩
    intro i j
    have member : R.vertex j∈order := List.getElem_mem _
    simp only [order,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with eq|eq|eq|eq|eq|eq|eq|eq <;> rw [eq]
    · exact apart i 0
    · exact b.val.property i
    · exact apart i 4
    · exact apart i 3
    · exact apart i 2
    · exact apart i 1
    · exact x.val.property i
    · exact apart i 5
theorem impossible {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+10≤4*δ)
    (stock : p+17≤2*δ) (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q)
    (none : ∀ h (fit : h+3≤5),¬Nonempty (FourRowNonconsecutive.Witnesses
      (fun (r : Fin 4) (z : Exterior P Q apart)=>G.Adj (firstRows (liftOutside P Q apart) h fit r).val z.val.val) 2)) :
    False := by
  classical
  let Z := Exterior P Q apart
  let T := liftOutside P Q apart
  obtain ⟨mode,valid,physical,coverage⟩ := Odd34TriangleFiveProfiles10.profile G P Q apart
    minimum margin free noStandard noDetour none
  have modeEq : mode=0 := by omega
  subst mode
  have bipartite (i j : Fin 6) : G.Adj (Q.vertex i) (Q.vertex j)↔i.val%2≠j.val%2 := by
    have audit : ∀ a b : Fin 6,matrix (targetFlag 0) a b=true ↔ a.val%2≠b.val%2 := by decide +kernel
    exact (physical i j).symm.trans (audit i j)
  have cover (h : Fin 3) (z : Z) : ∃ r : Fin 4,G.Adj (Q.vertex (slot h r)) z.val.val := by
    by_contra! missing
    have upper : score (targetFlag 0) h=13 := by
      have checked : ∀ i : Fin 3, score (targetFlag 0) i=13 := by decide +kernel
      exact checked h
    have spend := coverage h {z} (by simpa using missing)
    rw [Finset.card_singleton,upper] at spend
    omega
  have outsideNeighbor (s : Fin 6) : ∃ z : Z,G.Adj (Q.vertex s) z.val.val := by
    let node : Outside P := ⟨Q.vertex s,fun i=>apart i s⟩
    have prior := BicycleLengthBound.contacts_sparse G P noStandard (Q.vertex s) (fun i=>apart i s)
    have within := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q s
    have split := ShortWindowDetours.two_path_degree_split G P Q apart node
    have count := ShortWindowDetours.exterior_contacts G P Q apart node
    change degree G.Adj (Q.vertex s)=contacts P (Q.vertex s)+contacts Q (Q.vertex s)+
      outsideContacts T node at split
    change outsideContacts T node=Nat.card {z : Z // G.Adj (Q.vertex s) z.val.val} at count
    rw [Nat.card_eq_fintype_card] at count
    have given := minimum (Q.vertex s)
    obtain ⟨z,link⟩ := Fintype.card_pos_iff.mp (by omega : 0<Fintype.card {z : Z // G.Adj (Q.vertex s) z.val.val})
    exact ⟨z,link⟩
  obtain ⟨b,b0⟩ := outsideNeighbor 0
  obtain ⟨x,x1⟩ := outsideNeighbor 1
  have distinct : b.val.val≠x.val.val := by
    intro eq
    exact free _ _ _ (Q.step 0) b0 (eq.symm ▸ x1)
  obtain ⟨r,br⟩ := cover 1 b
  obtain ⟨s,xs⟩ := cover 2 x
  let i : Fin 6 := ⟨1+r.val,by omega⟩
  let j : Fin 6 := ⟨2+s.val,by omega⟩
  have bi : G.Adj b.val.val (Q.vertex i) := br.symm
  have xj : G.Adj x.val.val (Q.vertex j) := xs.symm
  have even : i.val%2=0 := by
    by_contra! odd
    exact free _ _ _ ((bipartite 0 i).mpr (by simpa using Ne.symm odd)) b0 bi.symm
  have odd : j.val%2=1 := by
    by_contra! even
    exact free _ _ _ ((bipartite 1 j).mpr (by simpa using Ne.symm even)) x1 xj.symm
  have ic : i=2 ∨ i=4 := by
    change (1+r.val)%2=0 at even
    have range := r.isLt
    by_cases two : 1+r.val=2
    · exact Or.inl (Fin.ext two)
    exact Or.inr (Fin.ext (by change 1+r.val=4;omega))
  have jc : j=3 ∨ j=5 := by
    change (2+s.val)%2=1 at odd
    have range := s.isLt
    by_cases three : 2+s.val=3
    · exact Or.inl (Fin.ext three)
    exact Or.inr (Fin.ext (by change 2+s.val=5;omega))
  exact noDetour (route G P Q apart b x distinct bipartite i j ic jc b0.symm bi x1.symm xj)

#print axioms impossible
end Erdos556External.Odd34TriangleFiveNoFans10
