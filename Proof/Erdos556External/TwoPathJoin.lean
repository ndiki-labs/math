module
import all Erdos556External.PathDoubleSweep
import all Erdos556.OddReturn

/-! Private proof candidate, Christian Hissibini. Selected BFG4.4 consumer.
The public root recruits the joining edges from actual contacts to two
vertex-disjoint paths. The spanning-graph degree interpretation is separate.
No preselected joining edge or Hamiltonian path is a premise. -/
namespace Erdos556External.TwoPathJoin
open Erdos556.OddWindows
open Erdos556.OddReturn (joinedVertex)
open PathDoubleSweep (contacts)
open scoped Classical
universe u
set_option autoImplicit false

private def reversePath {V : Type u} {edge : V → V → Prop} {a : Nat}
    (symm : ∀x y,edge x y → edge y x) (P : Path edge a) : Path edge a where
  vertex i := P.vertex ⟨a-1-i.val,by have := i.isLt;omega⟩
  injective := by
    intro i j same
    have values := congrArg Fin.val (P.injective same)
    change a-1-i.val=a-1-j.val at values
    have := i.isLt;have := j.isLt
    exact Fin.ext (by omega)
  step := by
    intro i
    have hi := i.isLt
    have step := symm _ _ (P.step ⟨a-2-i.val,by omega⟩)
    have e : a-2-i.val+1=a-1-i.val := by omega
    have f : a-1-(i.val+1)=a-2-i.val := by omega
    simpa only [e,f] using step

private theorem reverse_support {V : Type u} {edge : V → V → Prop} {a : Nat}
    (symm : ∀x y,edge x y → edge y x) (P : Path edge a) (v : V) :
    (∃i,(reversePath symm P).vertex i=v) ↔ ∃i,P.vertex i=v := by
  constructor
  · rintro ⟨i,hi⟩;exact ⟨_,hi⟩
  · rintro ⟨i,hi⟩
    refine ⟨⟨a-1-i.val,by have := i.isLt;omega⟩,?_⟩
    change P.vertex ⟨a-1-(a-1-i.val),_⟩=v
    have eq : a-1-(a-1-i.val)=i.val := by have := i.isLt;omega
    simpa only [eq] using hi

private def concatenate {V : Type u} {edge : V → V → Prop} {a b : Nat}
    (ha : 0<a) (hb : 0<b) (P : Path edge a) (Q : Path edge b)
    (apart : ∀i j,P.vertex i ≠ Q.vertex j)
    (bridge : edge (P.vertex ⟨a-1,by omega⟩) (Q.vertex ⟨0,hb⟩)) :
    Path edge (a+b) where
  vertex := joinedVertex P.vertex Q.vertex
  injective := by
    intro i j same
    unfold joinedVertex at same
    split at same <;> split at same
    · have eq := congrArg (fun x : Fin a => x.val) (P.injective same)
      exact Fin.ext eq
    · exact False.elim (apart _ _ same)
    · exact False.elim (apart _ _ same.symm)
    · have eq := congrArg Fin.val (Q.injective same)
      exact Fin.ext (by simp at eq;omega)
  step := by
    intro i
    have hi := i.isLt
    by_cases left : i.val<a
    · by_cases nextLeft : i.val+1<a
      · simpa only [joinedVertex,dite_eq_left left,dite_eq_left nextLeft] using
          P.step ⟨i.val,by omega⟩
      · have e : i.val=a-1 := by omega
        have f : i.val+1-a=0 := by omega
        have li : (⟨i.val,left⟩ : Fin a)=⟨a-1,by omega⟩ := Fin.ext e
        have ri : (⟨i.val+1-a,by omega⟩ : Fin b)=⟨0,hb⟩ := Fin.ext f
        simpa only [joinedVertex,dite_eq_left left,dite_eq_right nextLeft,li,ri] using bridge
    · have nextRight : ¬i.val+1<a := by omega
      have f : i.val+1-a=i.val-a+1 := by omega
      simpa only [joinedVertex,dite_eq_right left,dite_eq_right nextRight,f] using
        Q.step ⟨i.val-a,by omega⟩

private theorem concatenate_support {V : Type u} {edge : V → V → Prop} {a b : Nat}
    (ha : 0<a) (hb : 0<b) (P : Path edge a) (Q : Path edge b)
    (apart : ∀i j,P.vertex i ≠ Q.vertex j)
    (bridge : edge (P.vertex ⟨a-1,by omega⟩) (Q.vertex ⟨0,hb⟩)) (v : V) :
    (∃i,(concatenate ha hb P Q apart bridge).vertex i=v) ↔
      (∃i,P.vertex i=v) ∨ (∃i,Q.vertex i=v) := by
  constructor
  · rintro ⟨i,hi⟩
    change joinedVertex P.vertex Q.vertex i=v at hi
    unfold joinedVertex at hi
    split at hi
    · exact Or.inl ⟨_,hi⟩
    · exact Or.inr ⟨_,hi⟩
  · rintro (⟨i,hi⟩|⟨i,hi⟩)
    · refine ⟨⟨i.val,by have := i.isLt;omega⟩,?_⟩
      change joinedVertex P.vertex Q.vertex _=v
      simpa [joinedVertex,i.isLt] using hi
    · refine ⟨⟨a+i.val,by have := i.isLt;omega⟩,?_⟩
      change joinedVertex P.vertex Q.vertex _=v
      have outside : ¬a+i.val<a := by omega
      simpa [joinedVertex,outside] using hi

/-- If the desired consecutive pair is absent, the two actual contact
sets inject into the physical path. The terminal vertex is loopless. -/
private theorem pairing_bound {V : Type u} {edge : V → V → Prop} {p : Nat}
    (P : Path edge (p+1)) (y : V)
    (loopless : ¬edge (P.vertex ⟨p,by omega⟩) (P.vertex ⟨p,by omega⟩))
    (absent : ¬∃i j:Fin (p+1),i.val+1=j.val ∧
      edge (P.vertex ⟨p,by omega⟩) (P.vertex i) ∧ edge y (P.vertex j)) :
    contacts P (P.vertex ⟨p,by omega⟩)+contacts P y ≤ p+1 := by
  classical
  let A := {i:Fin (p+1) // edge (P.vertex ⟨p,by omega⟩) (P.vertex i)}
  let B := {j:Fin (p+1) // edge y (P.vertex j)}
  have before (i:A) : i.val.val<p := by
    have h := i.val.isLt
    by_contra no
    have eq : i.val=⟨p,by omega⟩ := Fin.ext (by change i.val.val=p;omega)
    exact loopless (by simpa only [eq] using i.property)
  let f : A → Fin (p+1) := fun i => ⟨i.val.val+1,by have := before i;omega⟩
  let g : B → Fin (p+1) := fun j => j.val
  have injf : Function.Injective f := by
    intro i j same
    have h := congrArg Fin.val same
    exact Subtype.ext (Fin.ext (by change i.val.val+1=j.val.val+1 at h;omega))
  have injg : Function.Injective g := fun _ _ same => Subtype.ext same
  have disjoint : ∀i j,f i ≠ g j := by
    intro i j same
    exact absent ⟨i.val,j.val,congrArg Fin.val same,i.property,j.property⟩
  let code : Sum A B → Fin (p+1) := Sum.elim f g
  have inj : Function.Injective code := by
    intro a b same
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (injf same)
      | inr b => exact False.elim (disjoint a b same)
    | inr a =>
      cases b with
      | inl b => exact False.elim (disjoint b a same.symm)
      | inr b => exact congrArg Sum.inr (injg same)
  have count := Fintype.card_le_of_injective code inj
  simpa only [Fintype.card_sum,Fintype.card_fin,contacts,A,B] using count

private theorem from_left_pair {V : Type u} {edge : V → V → Prop} {p q : Nat}
    (symm : ∀x y,edge x y → edge y x)
    (P : Path edge (p+1)) (Q : Path edge (q+1))
    (apart : ∀i j,P.vertex i ≠ Q.vertex j)
    (i j : Fin (p+1)) (consecutive : i.val+1=j.val)
    (first : edge (P.vertex ⟨p,by omega⟩) (P.vertex i))
    (second : edge (Q.vertex ⟨q,by omega⟩) (P.vertex j)) :
    ∃n:Nat,∃size:n=p+q+2,∃R:Path edge n,
      R.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨n-1,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
      ∀v,(∃t,R.vertex t=v) ↔ (∃t,P.vertex t=v) ∨ (∃t,Q.vertex t=v) := by
  have hi := i.isLt
  have hj := j.isLt
  have ilt : i.val<p := by omega
  let A : Path edge (i.val+1) := P.window (D:=i.val) ⟨0,by omega⟩
  let tail : Path edge (p-i.val) := {
    vertex t := P.vertex ⟨i.val+1+t.val,by have := t.isLt;omega⟩
    injective := by
      intro s t same
      have eq := congrArg Fin.val (P.injective same)
      change i.val+1+s.val=i.val+1+t.val at eq
      exact Fin.ext (by omega)
    step := by
      intro t
      have ht := t.isLt
      simpa only [Nat.add_assoc] using P.step ⟨i.val+1+t.val,by omega⟩ }
  let B := reversePath symm tail
  let C := reversePath symm Q
  have ab : ∀s t,A.vertex s ≠ B.vertex t := by
    intro s t same
    have st := s.isLt
    have tt := t.isLt
    have eq := congrArg Fin.val (P.injective same)
    change 0+s.val=i.val+1+(p-i.val-1-t.val) at eq
    omega
  have ac : ∀s t,A.vertex s ≠ C.vertex t := by
    intro s t;exact apart _ _
  have bc : ∀s t,B.vertex s ≠ C.vertex t := by
    intro s t;exact apart _ _
  have bridgeAB : edge (A.vertex ⟨i.val,by omega⟩) (B.vertex ⟨0,by omega⟩) := by
    have eq : i.val+1+(p-i.val-1-0)=p := by omega
    simpa only [A,Path.window,Nat.zero_add,B,reversePath,tail,eq] using symm _ _ first
  let AB := concatenate (by omega) (by omega) A B ab (by simpa using bridgeAB)
  have abc : ∀s t,AB.vertex s ≠ C.vertex t := by
    intro s t same
    have support := (concatenate_support (by omega) (by omega) A B ab (by simpa using bridgeAB) (C.vertex t)).mp ⟨s,same⟩
    rcases support with ⟨s,eq⟩|⟨s,eq⟩
    · exact ac s t eq
    · exact bc s t eq
  have bridgeBC : edge (AB.vertex ⟨(i.val+1)+(p-i.val)-1,by omega⟩) (C.vertex ⟨0,by omega⟩) := by
    have outside : ¬(i.val+1)+(p-i.val)-1<i.val+1 := by omega
    have index : (i.val+1)+(p-i.val)-1-(i.val+1)=p-i.val-1 := by omega
    have tailindex : i.val+1+(p-i.val-1-(p-i.val-1))=j.val := by omega
    simp only [AB,concatenate,joinedVertex,dite_eq_right outside,index,B,reversePath,tail,tailindex,C,Nat.sub_zero]
    exact symm _ _ second
  let R := concatenate (by omega) (by omega) AB C abc bridgeBC
  refine ⟨(i.val+1)+(p-i.val)+(q+1),by omega,R,?_,?_,?_⟩
  · simp [R,concatenate,joinedVertex,AB,A,Path.window]
  · simp [R,concatenate,joinedVertex,C,reversePath]
  · intro v
    rw [concatenate_support,concatenate_support,reverse_support,reverse_support]
    constructor
    · rintro ((⟨s,hs⟩|⟨s,hs⟩)|hq)
      · exact Or.inl ⟨_,hs⟩
      · exact Or.inl ⟨_,hs⟩
      · exact Or.inr hq
    · rintro (⟨s,hs⟩|hq)
      · by_cases left : s.val≤i.val
        · exact Or.inl (Or.inl ⟨⟨s.val,by omega⟩,by simpa [A,Path.window] using hs⟩)
        · refine Or.inl (Or.inr ⟨⟨s.val-(i.val+1),by have := s.isLt;omega⟩,?_⟩)
          change P.vertex ⟨i.val+1+(s.val-(i.val+1)),_⟩=v
          have eq : i.val+1+(s.val-(i.val+1))=s.val := by omega
          simpa only [eq] using hs
      · exact Or.inr hq

/-- Two disjoint actual paths with sufficiently many contacts of their
terminal vertices have a simple path joining their initial vertices and
containing exactly the union of their vertices. This recruits both joining
edges; zero-edge components are included in the same counting argument. -/
theorem join_of_contact_budget {V : Type u} {edge : V → V → Prop} {p q : Nat}
    (symm : ∀x y,edge x y → edge y x) (loopless : ∀x,¬edge x x)
    (P : Path edge (p+1)) (Q : Path edge (q+1))
    (apart : ∀i j,P.vertex i ≠ Q.vertex j)
    (dense : p+q+3 ≤ contacts P (P.vertex ⟨p,by omega⟩)+
      contacts Q (P.vertex ⟨p,by omega⟩)+contacts P (Q.vertex ⟨q,by omega⟩)+
      contacts Q (Q.vertex ⟨q,by omega⟩)) :
    ∃R:Path edge (p+q+2),
      R.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨p+q+1,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
      ∀v,(∃t,R.vertex t=v) ↔ (∃t,P.vertex t=v) ∨ (∃t,Q.vertex t=v) := by
  classical
  by_cases pair : ∃i j:Fin (p+1),i.val+1=j.val ∧
      edge (P.vertex ⟨p,by omega⟩) (P.vertex i) ∧ edge (Q.vertex ⟨q,by omega⟩) (P.vertex j)
  · obtain ⟨i,j,ij,hx,hy⟩ := pair
    obtain ⟨n,size,R,first,last,cover⟩ := from_left_pair symm P Q apart i j ij hx hy
    subst n
    exact ⟨R,first,by simpa using last,cover⟩
  · have boundP := pairing_bound P (Q.vertex ⟨q,by omega⟩) (loopless _) pair
    have pairQ : ∃i j:Fin (q+1),i.val+1=j.val ∧
        edge (Q.vertex ⟨q,by omega⟩) (Q.vertex i) ∧ edge (P.vertex ⟨p,by omega⟩) (Q.vertex j) := by
      by_contra absent
      have boundQ := pairing_bound Q (P.vertex ⟨p,by omega⟩) (loopless _) absent
      omega
    obtain ⟨i,j,ij,hy,hx⟩ := pairQ
    obtain ⟨n,size,R,first,last,cover⟩ := from_left_pair symm Q P (fun i j same => apart j i same.symm) i j ij hy hx
    have order : n=p+q+2 := by omega
    rcases order with rfl
    refine ⟨reversePath symm R,?_,?_,?_⟩
    · simpa [reversePath] using last
    · simpa [reversePath] using first
    · intro v
      rw [reverse_support,cover,or_comm]


private theorem partition_card {V : Type u} [Fintype V] {edge : V → V → Prop} {p q : Nat}
    (P : Path edge (p+1)) (Q : Path edge (q+1))
    (apart : ∀i j,P.vertex i ≠ Q.vertex j)
    (cover : ∀v,(∃i,P.vertex i=v) ∨ (∃j,Q.vertex j=v)) (pred : V → Prop) :
    Fintype.card {v // pred v} =
      Fintype.card {i:Fin (p+1) // pred (P.vertex i)}+
      Fintype.card {j:Fin (q+1) // pred (Q.vertex j)} := by
  classical
  let A := {i:Fin (p+1) // pred (P.vertex i)}
  let B := {j:Fin (q+1) // pred (Q.vertex j)}
  let f : Sum A B → {v // pred v} := Sum.elim
    (fun i => ⟨P.vertex i.val,i.property⟩) (fun j => ⟨Q.vertex j.val,j.property⟩)
  have inject : Function.Injective f := by
    intro a b same
    have values := congrArg Subtype.val same
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext (P.injective values))
      | inr b => exact False.elim (apart _ _ values)
    | inr a =>
      cases b with
      | inl b => exact False.elim (apart _ _ values.symm)
      | inr b => exact congrArg Sum.inr (Subtype.ext (Q.injective values))
  have onto : Function.Surjective f := by
    intro v
    rcases cover v.val with ⟨i,hi⟩|⟨j,hj⟩
    · refine ⟨Sum.inl ⟨i,by simpa only [hi] using v.property⟩,?_⟩
      exact Subtype.ext hi
    · refine ⟨Sum.inr ⟨j,by simpa only [hj] using v.property⟩,?_⟩
      exact Subtype.ext hj
  have count := Fintype.card_congr (Equiv.ofBijective f ⟨inject,onto⟩)
  simpa only [Fintype.card_sum] using count.symm

/-- Actual BFG4.4: two vertex-disjoint paths spanning a finite undirected
loopless graph, whose final vertices have degree sum at least |V|+1,
give a spanning simple path between their prescribed initial vertices. -/
theorem join_spanning {V : Type u} [Fintype V] {edge : V → V → Prop} {p q : Nat}
    (symm : ∀x y,edge x y → edge y x) (loopless : ∀x,¬edge x x)
    (P : Path edge (p+1)) (Q : Path edge (q+1))
    (apart : ∀i j,P.vertex i ≠ Q.vertex j)
    (cover : ∀v,(∃i,P.vertex i=v) ∨ (∃j,Q.vertex j=v))
    (dense : Fintype.card V+1 ≤
      Fintype.card {v // edge (P.vertex ⟨p,by omega⟩) v}+
      Fintype.card {v // edge (Q.vertex ⟨q,by omega⟩) v}) :
    ∃R:Path edge (p+q+2),
      R.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨p+q+1,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
      ∀v,∃t,R.vertex t=v := by
  classical
  have order : Fintype.card V=p+q+2 := by
    have count := partition_card P Q apart cover (fun _ => True)
    simp only [Fintype.card_subtype_true,Fintype.card_fin] at count
    omega
  have first := partition_card P Q apart cover (edge (P.vertex ⟨p,by omega⟩))
  have second := partition_card P Q apart cover (edge (Q.vertex ⟨q,by omega⟩))
  change Fintype.card {v // edge (P.vertex ⟨p,by omega⟩) v} =
    contacts P (P.vertex ⟨p,by omega⟩)+contacts Q (P.vertex ⟨p,by omega⟩) at first
  change Fintype.card {v // edge (Q.vertex ⟨q,by omega⟩) v} =
    contacts P (Q.vertex ⟨q,by omega⟩)+contacts Q (Q.vertex ⟨q,by omega⟩) at second
  have budget : p+q+3 ≤ contacts P (P.vertex ⟨p,by omega⟩)+
      contacts Q (P.vertex ⟨p,by omega⟩)+contacts P (Q.vertex ⟨q,by omega⟩)+
      contacts Q (Q.vertex ⟨q,by omega⟩) := by omega
  obtain ⟨R,firstR,lastR,coverage⟩ := join_of_contact_budget symm loopless P Q apart budget
  exact ⟨R,firstR,lastR,fun v => (coverage v).mpr (cover v)⟩

#check join_of_contact_budget
#print axioms join_of_contact_budget
#check join_spanning
#print axioms join_spanning
end Erdos556External.TwoPathJoin
