module
public meta import Lean.PrivateName
import all OddTriangleSixDetour13
import all Erdos556External.Even47DetourIncidence
import all OddDetourWitnessBounds

namespace Erdos556External.Odd30TriangleSixDetour13
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

macro "odd75TriangleSixFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))


macro "sixHistorical%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddTriangleSixDetour13 name.getId))

private theorem path_contacts {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7)
    (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z) (x : V) :
    contacts Q x≤4 := by
  classical
  let Neighbours := {i : Fin 7 // G.Adj x (Q.vertex i)}
  let pair (i : Neighbours) : Fin 4 := ⟨i.val.val/2,by have := i.val.isLt;omega⟩
  have once : Function.Injective pair := by
    intro i j same
    have half : i.val.val/2=j.val.val/2 := congrArg Fin.val same
    apply Subtype.ext
    apply Fin.ext
    by_contra separate
    have first (a b : Neighbours) (close : a.val.val+1=b.val.val) : False := by
      let k : Fin 6 := ⟨a.val.val,by have := b.val.isLt;omega⟩
      have start : k.castSucc=a.val := Fin.ext rfl
      have finish : k.succ=b.val := Fin.ext close
      have hit : G.Adj (Q.vertex k.castSucc) (Q.vertex k.succ) := Q.step k
      rw [start,finish] at hit
      exact free x (Q.vertex a.val) (Q.vertex b.val) a.property b.property hit
    rcases (show i.val.val+1=j.val.val ∨ j.val.val+1=i.val.val by omega) with left|right
    · exact first i j left
    exact first j i right
  have count := Fintype.card_le_of_injective pair once
  rw [Fintype.card_fin] at count
  exact count

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+13≤4*δ)
    (room : p+11≤2*δ)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let Z := Exterior P Q apart
    let T := liftOutside P Q apart
    let U := firstRows T 0 (by decide : 0+3≤6)
    obtain ⟨found⟩ := (sixHistorical% Erdos556External.OddTriangleSixDetour13.recruit) G minimum margin triangleFree P Q apart noStandard noDetour
    have index (r : Fin 4) : (U r).val=Q.vertex (r.castAdd 3) :=
      congrArg Q.vertex (Fin.ext (Nat.zero_add _))
    have firstFan : FourRowNonconsecutive.Witnesses
        (fun (r : Fin 4) (z : Z)=>G.Adj (U r).val z.val.val) 2 := by
      simpa only [index] using found
    let b := firstFan.vertices 0
    let c := firstFan.vertices 1
    obtain ⟨bFull,cFull,coversFirst,onlyFirst⟩ :=
      (sixHistorical% Erdos556External.OddTriangleSixDetour13.cover) G minimum margin triangleFree P Q apart noStandard noDetour 0 (by decide) firstFan
    have allEven (r : Fin 2) : G.Adj (firstFan.vertices r).val.val (Q.vertex 0) ∧
        G.Adj (firstFan.vertices r).val.val (Q.vertex 2) ∧
          G.Adj (firstFan.vertices r).val.val (Q.vertex 4) ∧
            G.Adj (firstFan.vertices r).val.val (Q.vertex 6) := by
      have either : r=0 ∨ r=1 := by omega
      rcases either with rfl|rfl
      · exact (sixHistorical% Erdos556External.OddTriangleSixDetour13.four_hits_even) G P Q apart noDetour b bFull
      exact (sixHistorical% Erdos556External.OddTriangleSixDetour13.four_hits_even) G P Q apart noDetour c cFull
    let later := firstRows T 1 (by decide : 1+3≤6)
    let secondFan : FourRowNonconsecutive.Witnesses
        (fun (r : Fin 4) (z : Z)=>G.Adj (later r).val z.val.val) 2 :=
      ⟨1,3,by decide,firstFan.vertices,firstFan.distinct,
        fun r=>(allEven r).2.1.symm,fun r=>(allEven r).2.2.1.symm⟩
    obtain ⟨_,_,coversSecond,_⟩ :=
      (sixHistorical% Erdos556External.OddTriangleSixDetour13.cover) G minimum margin triangleFree P Q apart noStandard noDetour 1 (by decide) secondFan
    have transfer (x : Z) (edge : G.Adj (Q.vertex 1) x.val.val) : G.Adj (Q.vertex 3) x.val.val := by
      obtain ⟨r,hit⟩ := coversSecond x
      have choices : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
      rcases choices with rfl|rfl|rfl|rfl
      · exact False.elim (onlyFirst 0 2 (by decide) x ⟨hit,edge⟩)
      · exact False.elim (onlyFirst 1 2 (by decide) x ⟨hit,edge⟩)
      · exact False.elim (onlyFirst 3 2 (by decide) x ⟨hit,edge⟩)
      exact hit
    let middle : Outside P := ⟨Q.vertex 1,fun k=>apart k 1⟩
    have toP := BicycleLengthBound.contacts_sparse G P noStandard (Q.vertex 1) (fun k=>apart k 1)
    have toQ := path_contacts G Q triangleFree (Q.vertex 1)
    have split := ShortWindowDetours.two_path_degree_split G P Q apart middle
    have count := ShortWindowDetours.exterior_contacts G P Q apart middle
    change degree G.Adj (Q.vertex 1)=contacts P (Q.vertex 1)+contacts Q (Q.vertex 1)+
      outsideContacts T middle at split
    change outsideContacts T middle=Nat.card {z : Z // G.Adj (Q.vertex 1) z.val.val} at count
    rw [Nat.card_eq_fintype_card] at count
    have stock := minimum (Q.vertex 1)
    have existsX : 0<Fintype.card {z : Z // G.Adj (Q.vertex 1) z.val.val} := by omega
    obtain ⟨x,atOne⟩ := Fintype.card_pos_iff.mp existsX
    have atThree := transfer x atOne
    have b0 := (allEven 0).1
    have b2 := (allEven 0).2.1
    have bNotOne : ¬G.Adj (Q.vertex 1) b.val.val := by
      intro hit
      exact triangleFree _ _ _ (Q.step 0) b0.symm hit
    have bx : b.val.val≠x.val.val := fun eq=>bNotOne (eq.symm ▸ atOne)
    have bFresh (i : Fin 7) : Q.vertex i≠b.val.val :=
      fun same=>b.property i (Subtype.ext same)
    have xFresh (i : Fin 7) : Q.vertex i≠x.val.val :=
      fun same=>x.property i (Subtype.ext same)
    let order : List V := [Q.vertex 0,b.val.val,Q.vertex 2,Q.vertex 1,x.val.val,
      Q.vertex 3,Q.vertex 4,Q.vertex 5,Q.vertex 6]
    have distinct : order.Nodup := by
      have pathOnce (i j : Fin 7) : Q.vertex i=Q.vertex j ↔ i=j :=
        Q.injective.eq_iff
      simp [order,List.nodup_cons,pathOnce,bFresh,xFresh,fun k=>(bFresh k).symm,
        fun k=>(xFresh k).symm,bx]
    have steps : Erdos556Splices.Chain G.Adj order :=
      .cons b0.symm (.cons b2 (.cons (Q.step 1).symm (.cons atOne (.cons atThree.symm
        (.cons (Q.step 3) (.cons (Q.step 4) (.cons (Q.step 5) (.single _))))))))
    let R : Path G.Adj 9 := Erdos556.IndexedPaths.ofList order ⟨distinct,steps⟩ rfl
    apply noDetour
    refine ⟨2,by decide,by decide,R,rfl,rfl,?_⟩
    intro i j
    have present : R.vertex j∈order := List.getElem_mem _
    simp only [order,List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with same|same|same|same|same|same|same|same|same <;> rw [same]
    · exact apart i 0
    · exact b.val.property i
    · exact apart i 2
    · exact apart i 1
    · exact x.val.property i
    · exact apart i 3
    · exact apart i 4
    · exact apart i 5
    exact apart i 6
  exact Or.inl (Classical.byContradiction noStandard)

#print axioms extend
end Erdos556External.Odd30TriangleSixDetour13
