module
public meta import Lean.PrivateName
import all C36ThreeFanExecute
import all Odd31ThreeDetour10

namespace Erdos556External.C36ThreeMixedAny
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd34FanPhysical Odd35LocalRoute Odd31ThreeFanData C36ThreeFanData
open scoped Classical
set_option autoImplicit false
universe u

private def core (mirror wing rim joined : Bool) : Edges :=
  [(0,1),(1,2),(2,3),(0,5),(3,5)] ++
    (if mirror then [(1,4),(3,4)] else [(0,4),(2,4)]) ++
    (if wing then (if mirror then [(1,3)] else [(0,2)]) else []) ++
    (if rim then [(0,3)] else []) ++ (if joined then [(4,5)] else [])

set_option maxHeartbeats 0 in
private theorem plans (mirror wing rim joined : Bool) : C36ThreeFanData.Result (core mirror wing rim joined) := by
  cases mirror <;> cases wing <;> cases rim <;> cases joined
  · exact Or.inr ⟨⟨[1, 2, 3, 4],[1, 0, 4, 2, 3],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,3),[some 0, some 4, some 2, some 1, none, some 3]), ((1,4),[some 0, some 1, none, some 4, some 2, some 3]), ((2,3),[some 0, some 1, some 2, none, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((3,4),[some 0, some 1, some 2, some 4, none, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inl ⟨[0, 5, 4, 2, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 4, 0, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 2, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((2,5),[some 0, some 5, none, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inl ⟨[0, 5, 4, 2, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 3, 4],[1, 0, 4, 2, 3],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,3),[some 0, some 2, some 1, none, some 3]), ((1,4),[some 0, some 1, none, some 4, some 2, some 3]), ((2,3),[some 0, some 1, some 2, none, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((3,4),[some 0, some 2, some 4, none, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 4, 5, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 4, 0, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 2, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((2,5),[some 0, some 2, none, some 5, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 4, 5, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4],[0, 1, 2, 3, 4],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,2),[some 0, none, some 2, some 1, some 4, some 3]), ((0,4),[some 0, none, some 4, some 1, some 2, some 3]), ((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[2, 1, 4, 3, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 5, none, some 2, some 3]), ((4,5),[some 0, some 5, none, some 4, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4],[0, 1, 2, 3, 4],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,2),[some 0, none, some 2, some 1, some 3]), ((0,4),[some 0, none, some 4, some 1, some 3]), ((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[2, 1, 4, 3, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 5, none, some 2, some 3]), ((4,5),[some 0, some 5, none, some 4, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩

macro "c36ThreeMixedAnyFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd31ThreeDetour10 name.getId))

set_option maxHeartbeats 1800000 in
private theorem actual {V : Type u} (G : SimpleGraph V) {p : Nat}
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (b c : Exterior P Q apart) (mirror wing rim joined : Bool)
    (aLink : (mirror=false ∧ wing=true) ↔ G.Adj (Q.vertex 0) (Q.vertex 2))
    (dLink : (mirror=true ∧ wing=true) ↔ G.Adj (Q.vertex 1) (Q.vertex 3))
    (eLink : rim=true ↔ G.Adj (Q.vertex 0) (Q.vertex 3))
    (bLinks : ∀ r : Fin 4,
      (if mirror then r=1 ∨ r=3 else r=0 ∨ r=2) ↔ G.Adj (Q.vertex r) b.val.val)
    (cLinks : ∀ r : Fin 4,(r=0 ∨ r=3) ↔ G.Adj (Q.vertex r) c.val.val)
    (fLink : joined=true ↔ G.Adj b.val.val c.val.val) :
    ∀ i j,link (core mirror wing rim joined) i j ↔ G.Adj (labels b c i) (labels b c j) := by
  classical
  have s01 : G.Adj (Q.vertex 0) (Q.vertex 1) := Q.step 0
  have s12 : G.Adj (Q.vertex 1) (Q.vertex 2) := Q.step 1
  have s23 : G.Adj (Q.vertex 2) (Q.vertex 3) := Q.step 2
  have l0 : labels b c 0=Q.vertex 0 := rfl
  have l1 : labels b c 1=Q.vertex 1 := rfl
  have l2 : labels b c 2=Q.vertex 2 := rfl
  have l3 : labels b c 3=Q.vertex 3 := rfl
  have l4 : labels b c 4=b.val.val := rfl
  have l5 : labels b c 5=c.val.val := rfl
  have bReverse (r : Fin 4) : G.Adj b.val.val (Q.vertex r) ↔
      (if mirror then r=1 ∨ r=3 else r=0 ∨ r=2) :=
    (G.adj_comm _ _).trans (bLinks r).symm
  have cReverse (r : Fin 4) : G.Adj c.val.val (Q.vertex r) ↔ (r=0 ∨ r=3) :=
    (G.adj_comm _ _).trans (cLinks r).symm
  have aRev : G.Adj (Q.vertex 2) (Q.vertex 0) ↔ (mirror=false ∧ wing=true) := (G.adj_comm _ _).trans aLink.symm
  have dRev : G.Adj (Q.vertex 3) (Q.vertex 1) ↔ (mirror=true ∧ wing=true) := (G.adj_comm _ _).trans dLink.symm
  have eRev : G.Adj (Q.vertex 3) (Q.vertex 0) ↔ rim=true := (G.adj_comm _ _).trans eLink.symm
  have fRev : G.Adj c.val.val b.val.val ↔ joined=true := (G.adj_comm _ _).trans fLink.symm
  have tags (k : Tag) : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by fin_cases k <;> decide
  intro i j
  cases mirror <;> cases wing <;> cases rim <;> cases joined <;>
    rcases tags i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases tags j with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [link,core,l0,l1,l2,l3,l4,l5,G.irrefl,
      s01,s01.symm,s12,s12.symm,s23,s23.symm,←eLink,eRev,←aLink,←dLink,←fLink,
      ←bLinks,←cLinks,bReverse,cReverse,aRev,dRev,fRev]

theorem exclude {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (five : 5≤surplus)
    (stock : 34≤δ+surplus) (long : 14≤p)
    (wide : 16≤p ∨ 6≤surplus)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c)
    (mirror wing rim : Bool) (aLink : (mirror=false ∧ wing=true) ↔ G.Adj (Q.vertex 0) (Q.vertex 2))
    (dLink : (mirror=true ∧ wing=true) ↔ G.Adj (Q.vertex 1) (Q.vertex 3))
    (eLink : rim=true ↔ G.Adj (Q.vertex 0) (Q.vertex 3))
    (fromB : G.Adj (Q.vertex (if mirror then 1 else 0)) b.val.val)
    (toB : G.Adj (Q.vertex (if mirror then 3 else 2)) b.val.val)
    (fromC : G.Adj (Q.vertex 0) c.val.val) (toC : G.Adj (Q.vertex 3) c.val.val) : False := by
  classical
  let T := liftOutside P Q apart
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  have sparse (z : Exterior P Q apart) : contacts Q z.val.val≤2 := by
    have degree := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift z.val z.property
    change 2*contacts Q z.val.val≤5 at degree
    omega
  have bLinks (r : Fin 4) :
      (if mirror then r=1 ∨ r=3 else r=0 ∨ r=2) ↔ G.Adj (Q.vertex r) b.val.val := by
    cases mirror
    · exact (c36ThreeMixedAnyFact% Erdos556External.Odd31ThreeDetour10.fan_links) G Q _ _ _
        (by decide : (0 : Fin 4)≠2) fromB toB (sparse b) r
    · exact (c36ThreeMixedAnyFact% Erdos556External.Odd31ThreeDetour10.fan_links) G Q _ _ _
        (by decide : (1 : Fin 4)≠3) fromB toB (sparse b) r
  have cLinks (r : Fin 4) : (r=0 ∨ r=3) ↔ G.Adj (Q.vertex r) c.val.val :=
    (c36ThreeMixedAnyFact% Erdos556External.Odd31ThreeDetour10.fan_links) G Q _ _ _
      (by decide : (0 : Fin 4)≠3) fromC toC (sparse c) r
  let joined := decide (G.Adj b.val.val c.val.val)
  have fLink : joined=true ↔ G.Adj b.val.val c.val.val := Iff.of_eq decide_eq_true_eq
  exact C36ThreeFanExecute.exclude G minimum margin five stock long wide P Q apart standard detour b c different
    (core mirror wing rim joined) (actual G P Q apart b c mirror wing rim joined aLink dLink eLink bLinks cLinks fLink)
    (plans mirror wing rim joined)

#print axioms exclude
end Erdos556External.C36ThreeMixedAny
