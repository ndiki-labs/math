module
import all Odd33TightContacts
import all Erdos556External.BicycleCyclePair
import all Erdos556External.ActualCoreComponents

namespace Erdos556External.Odd33TriangleEnds
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension PathDoubleSweep BicycleCyclePair CommonNeighborExtension
open scoped Classical
set_option autoImplicit false

theorem close_with {V : Type} [Fintype V] (G : SimpleGraph V) {p q : Nat}
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (pPos : 0<p) (qPos : 0<q)
    (first : Q.vertex 0 = P.vertex (Fin.last p))
    (last : Q.vertex (Fin.last q) = P.vertex 0)
    (fresh : ∀ j : Fin (q+1), 0<j.val → j.val<q → ∀ i, P.vertex i ≠ Q.vertex j) :
    (labelled G).HasCycleLength (p+q) := by
  let e := Fintype.equivFin V
  let S := labelledPath G P
  let R := (labelledPath G Q).reframe (congrArg e first) (congrArg e last)
  apply (labelled G).cycle_of_two_paths S R pPos qPos
  intro i j beforeI beforeJ same
  have physical : P.vertex i = Q.vertex j := e.injective same
  by_cases zero : j.val=0
  · have j0 : j=0 := Fin.ext zero
    have atEnd : i=Fin.last p := P.injective (physical.trans
      ((congrArg Q.vertex j0).trans first))
    exact (Nat.ne_of_lt beforeI) (congrArg Fin.val atEnd)
  exact fresh j (by omega) beforeJ i physical

private theorem missing_only {V : Type} [Fintype V] (G : SimpleGraph V)
    (D : Set V) (c : V) (single : D = {c}) (x : ↥(Dᶜ)) (missing : ¬G.Adj x.val c) :
    degree G.Adj x.val ≤ degree (G.induce Dᶜ).Adj x := by
  have member (w : V) (h : w ∈ D) : w=c := by simpa only [single,Set.mem_singleton_iff] using h
  let lift (v : {w // G.Adj x.val w}) :
      {w : ↥(Dᶜ) // (G.induce Dᶜ).Adj x w} :=
    ⟨⟨v.val, by
      change v.val ∉ D
      intro included
      exact missing (member v.val included ▸ v.property)⟩, v.property⟩
  apply Fintype.card_le_of_injective lift
  intro a b same
  exact Subtype.ext (congrArg (fun w => w.val.val) same)

theorem unique_low {V : Type} [Fintype V] (G : SimpleGraph V) {p : Nat}
    (T : OddBase G 1) (B : Bicycle T p) (positions : p=63 ∨ p=64)
    (minimum : ∀ v, 42≤degree G.Adj v)
    (noCycle : ¬(labelled G).HasCycleLength 67) (absent : ¬Extends B.standardDeleted)
    (z x y : Outside B.standardDeleted)
    (xz : (G.induce T.deletedᶜ).Adj x.val z.val)
    (zy : (G.induce T.deletedᶜ).Adj z.val y.val)
    (lowX : outsideContacts B.standardDeleted x.val < 25)
    (lowY : outsideContacts B.standardDeleted y.val < 25) : x=y := by
  classical
  by_contra different
  let D := T.deleted
  let H := G.induce Dᶜ
  let c := T.path.vertex (2 : Fin 3)
  let P := B.standardDeleted
  let a := B.standard.vertex 0
  let b := B.standard.vertex (Fin.last p)
  have single : D = {c} := by
    ext v
    change (∃ j : Fin 3, (j.val≠0 ∧ j.val≠1) ∧ T.path.vertex j=v) ↔ v=c
    constructor
    · rintro ⟨j,h,rfl⟩
      have index : j = (2 : Fin 3) := by apply Fin.ext; have := j.isLt; simpa using (show j.val=2 by omega)
      exact congrArg T.path.vertex index
    · rintro rfl
      exact ⟨2,by decide,rfl⟩
  have cIn : c ∈ D := single.symm ▸ Set.mem_singleton c
  have dc : D.ncard=1 := by rw [single, Set.ncard_singleton]
  have retained (v : ↥(Dᶜ)) : 41≤degree H.Adj v := by
    have old := minimum v.val
    have lost := degree_after_deletion G D v
    change degree G.Adj v.val ≤ degree H.Adj v + D.ncard at lost
    omega
  have cX : 17≤contacts P x.val := by
    have split := degree_split P x.val
    change degree H.Adj x.val = contacts P x.val + outsideContacts P x.val at split
    have deg := retained x.val
    change outsideContacts P x.val < 25 at lowX
    omega
  have cY : 17≤contacts P y.val := by
    have split := degree_split P y.val
    change degree H.Adj y.val = contacts P y.val + outsideContacts P y.val at split
    have deg := retained y.val
    change outsideContacts P y.val < 25 at lowY
    omega
  have ne : x.val ≠ y.val := fun eq => different (Subtype.ext eq)
  have sweep : 2*(contacts P x.val+contacts P y.val) < p+6 := by
    by_contra! enough
    exact absent (extend_through_common (fun _ _ e => e.symm) (fun _ h => H.irrefl h)
      P x.val y.val z.val ne x.property y.property z.property xz zy enough)
  have cx : contacts P x.val=17 := by omega
  have cy : contacts P y.val=17 := by omega
  have adjC (v : ↥(Dᶜ)) (n : contacts P v=17) (low : outsideContacts P v<25) :
      G.Adj v.val c := by
    by_contra missing
    have lifts := missing_only G D c single v missing
    have deg := minimum v.val
    have split := degree_split P v
    change degree H.Adj v = contacts P v + outsideContacts P v at split
    change degree G.Adj v.val ≤ degree H.Adj v at lifts
    omega
  have xc : G.Adj x.val.val c := adjC x.val cx lowX
  have yc : G.Adj y.val.val c := adjC y.val cy lowY
  have ca : G.Adj c a := by
    change G.Adj c (B.standard.vertex ⟨0,by omega⟩)
    rw [B.first]
    exact T.close
  have bc : G.Adj b c := by
    change G.Adj (B.standard.vertex ⟨p,by omega⟩) c
    rw [B.last]
    exact T.path.step (1 : Fin 2)
  have contactBudget := Odd33TightContacts.budget (fun _ _ e => e.symm)
    (fun _ e => H.irrefl e) P x.val y.val z.val ne x.property y.property z.property
    xz zy (by omega) absent
  have xy : x.val.val ≠ y.val.val := fun eq => ne (Subtype.ext eq)
  have xC : x.val.val ≠ c := fun eq => x.val.property (eq.symm ▸ cIn)
  have yC : y.val.val ≠ c := fun eq => y.val.property (eq.symm ▸ cIn)
  have avoidX (j) : B.standard.vertex j ≠ x.val.val := fun eq => x.property j (Subtype.ext eq)
  have avoidY (j) : B.standard.vertex j ≠ y.val.val := fun eq => y.property j (Subtype.ext eq)
  have avoidC (j) : B.standard.vertex j ≠ c := fun eq => (P.vertex j).property (show B.standard.vertex j ∈ D from eq.symm ▸ cIn)
  have differentEnds : b ≠ a := fun eq => by
    have number := congrArg Fin.val (B.standard.injective eq)
    change p=0 at number
    omega
  change 2*(contacts P x.val+contacts P y.val)
    + (if G.Adj y.val.val a then 0 else 1) + (if G.Adj x.val.val b then 0 else 1) ≤ p+5 at contactBudget
  have close4 (start : G.Adj y.val.val a) (finish : G.Adj x.val.val b) (size : p=63) : False := by
    let R : Path G.Adj 5 := Erdos556.IndexedPaths.ofList [b,x.val.val,c,y.val.val,a]
      ⟨by simp [List.nodup_cons, differentEnds, avoidX, avoidY, avoidC, b, a,
          xy, xC, Ne.symm (avoidX 0), Ne.symm (avoidY 0), Ne.symm (avoidC 0), Ne.symm yC],
        .cons finish.symm (.cons xc (.cons yc.symm (.cons start (.single _))))⟩ rfl
    have witness := close_with G B.standard R (by omega) (by decide) rfl rfl (by
      intro j begin finish i
      have cases : j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
      rcases cases with h|h|h
      · simpa [R,Erdos556.IndexedPaths.ofList,h] using avoidX i
      · simpa [R,Erdos556.IndexedPaths.ofList,h] using avoidC i
      · simpa [R,Erdos556.IndexedPaths.ofList,h] using avoidY i)
    apply noCycle
    simpa only [size] using witness
  have closeRight (finish : G.Adj x.val.val b) (size : p=64) : False := by
    let R : Path G.Adj 4 := Erdos556.IndexedPaths.ofList [b,x.val.val,c,a]
      ⟨by simp [List.nodup_cons, differentEnds, avoidX, avoidC, b, a,
          xC, Ne.symm (avoidX 0), Ne.symm (avoidC 0)],
        .cons finish.symm (.cons xc (.cons ca (.single _)))⟩ rfl
    have witness := close_with G B.standard R (by omega) (by decide) rfl rfl (by
      intro j begin finish i
      have cases : j.val=1 ∨ j.val=2 := by omega
      rcases cases with h|h
      · simpa [R,Erdos556.IndexedPaths.ofList,h] using avoidX i
      · simpa [R,Erdos556.IndexedPaths.ofList,h] using avoidC i)
    apply noCycle
    simpa only [size] using witness
  have closeLeft (start : G.Adj y.val.val a) (size : p=64) : False := by
    let R : Path G.Adj 4 := Erdos556.IndexedPaths.ofList [b,c,y.val.val,a]
      ⟨by simp [List.nodup_cons, differentEnds, avoidY, avoidC, b, a,
          Ne.symm yC, Ne.symm (avoidY 0), Ne.symm (avoidC 0)],
        .cons bc (.cons yc.symm (.cons start (.single _)))⟩ rfl
    have witness := close_with G B.standard R (by omega) (by decide) rfl rfl (by
      intro j begin finish i
      have cases : j.val=1 ∨ j.val=2 := by omega
      rcases cases with h|h
      · simpa [R,Erdos556.IndexedPaths.ofList,h] using avoidC i
      · simpa [R,Erdos556.IndexedPaths.ofList,h] using avoidY i)
    apply noCycle
    simpa only [size] using witness
  by_cases start : G.Adj y.val.val a <;> by_cases finish : G.Adj x.val.val b
  · rcases positions with h|h
    · exact close4 start finish h
    · exact closeRight finish h
  · exact closeLeft start (by simp only [ite_eq_left start,ite_eq_right finish] at contactBudget; omega)
  · exact closeRight finish (by simp only [ite_eq_right start,ite_eq_left finish] at contactBudget; omega)
  · simp only [ite_eq_right start,ite_eq_right finish] at contactBudget
    omega
#print axioms close_with
#print axioms unique_low
end Erdos556External.Odd33TriangleEnds
