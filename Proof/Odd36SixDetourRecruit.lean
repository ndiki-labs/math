module
public meta import Lean.PrivateName
import all Odd36SixDetourScore
import all Odd36SixDetourDense
import all Odd36SixDetourMissing

namespace Erdos556External.Odd36SixDetourRecruit

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "oldSix%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39SixDetour name.getId))

private theorem sum_seven (f : Fin 7→Nat) :
    (∑ j : Fin 7,f j)=f 0+f 1+f 2+f 3+f 4+f 5+f 6 := by
  have stock : (Finset.univ : Finset (Fin 7))={0,1,2,3,4,5,6} := by decide +kernel
  rw [stock,Finset.sum_insert (by decide : (0 : Fin 7)∉({1,2,3,4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (1 : Fin 7)∉({2,3,4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (2 : Fin 7)∉({3,4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (3 : Fin 7)∉({4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (4 : Fin 7)∉({5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (5 : Fin 7)∉({6} : Finset (Fin 7))),Finset.sum_singleton]
  omega

private def quad (a b c d : Fin 7) (i : Fin 4) : Fin 7 :=
  if i=0 then a else if i=1 then b else if i=2 then c else d

private def special : Odd36SixDetourPlans.Plan :=
  ⟨(quad 0 1 2 3), (quad 3 4 5 6), 3, 2, [2, 7, 10, 11, 15],
   [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
    ((0, 3), [some 0, none, some 3, some 2, some 1, some 4, some 5, some 6]),
    ((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
    ((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5, some 6]),
    ((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
    ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
    ((3, 5), [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]),
    ((3, 6), [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]),
    ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
    ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6]),
    ((1, 4), [some 0, some 1, none, some 4, some 3, some 2, some 5, some 6]),
    ((1, 5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6]),
    ((1, 6), [some 0, some 3, some 4, some 5, some 2, some 1, none, some 6])]⟩

theorem recruit {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+14≤4*δ) (long : 12≤p) (stock : 11≤δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    ∃ h : Nat,∃ room : h+3≤6,(h=0 ∨ h=3) ∧ Nonempty (FourRowNonconsecutive.Witnesses
      (fun (i : Fin 4) (z : Exterior P Q apart)=>G.Adj (firstRows (liftOutside P Q apart) h room i).val z.val.val) 2) := by
  classical
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let A (h : Nat) (room : h+3≤6) := firstRows T h room
  let row (h : Nat) (room : h+3≤6) (r : Fin 4) (z : Z) := G.Adj (A h room r).val z.val.val
  let count (h : Nat) (room : h+3≤6) (r : Fin 4) := Fintype.card {z // row h room r z}
  let score (h : Nat) (room : h+3≤6) := fourSum (count h room)
  let u (i : Fin 7) := contacts P (Q.vertex i)
  let v (i : Fin 7) := contacts Q (Q.vertex i)
  have room0 : 0+3≤6 := by decide
  have room3 : 3+3≤6 := by decide
  have disjoint (h : Nat) (room : h+3≤6) (i j : Fin 4)
      (step : i.val+1=j.val) (z : Z) : ¬(row h room i z ∧ row h room j z) :=
    consecutive_disjoint G P Q apart detour h room i j step z
  by_cases noLeft : Nonempty (FourRowNonconsecutive.Witnesses (row 0 room0) 2)
  · exact ⟨0,room0,.inl rfl,noLeft⟩
  by_cases noRight : Nonempty (FourRowNonconsecutive.Witnesses (row 3 room3) 2)
  · exact ⟨3,room3,.inr rfl,noRight⟩
  have left : ¬Fintype.card Z+3<score 0 room0 :=
    fun hi=>noLeft (FourRowNonconsecutive.recruit (row 0 room0) 2 (by decide) (disjoint 0 room0) hi)
  have right : ¬Fintype.card Z+3<score 3 room3 :=
    fun hi=>noRight (FourRowNonconsecutive.recruit (row 3 room3) 2 (by decide) (disjoint 3 room3) hi)
  have split (h : Nat) (room : h+3≤6) :
      4*δ≤fourSum (fun i=>contacts P (A h room i).val)+
        fourSum (fun i=>contacts Q (A h room i).val)+score h room := by
    have total := four_split G minimum P Q apart (A h room)
    unfold fourSum at total ⊢
    dsimp only at total ⊢
    rw [exterior_rows G P Q apart (A h room) 0,exterior_rows G P Q apart (A h room) 1,
      exterior_rows G P Q apart (A h room) 2,exterior_rows G P Q apart (A h room) 3] at total
    exact total
  have l := split 0 room0
  have r := split 3 room3
  change 4*δ≤u 0+u 1+u 2+u 3+(v 0+v 1+v 2+v 3)+score 0 room0 at l
  change 4*δ≤u 3+u 4+u 5+u 6+(v 3+v 4+v 5+v 6)+score 3 room3 at r
  have vBound (i : Fin 7) : v i≤6 := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i
  have e0 := vBound 0
  have e1 := vBound 1
  have e2 := vBound 2
  have e3 := vBound 3
  have e4 := vBound 4
  have e5 := vBound 5
  have e6 := vBound 6
  have order := split_order G P Q apart
  change Fintype.card V=p+6+2+Fintype.card Z at order
  have middle : 2*u 3≤p+2 := BicycleLengthBound.contacts_sparse G P standard (Q.vertex 3)
    (fun i=>apart i 3)
  have all := contacts_total G P Q apart standard
  change (∑ j : Fin 7,u j)≤p+7 at all
  rw [sum_seven] at all
  have weighted : 36≤(∑ i : Fin 7,v i)+v 3 := by
    rw [sum_seven]
    omega
  by_cases rich : 37≤(∑ i : Fin 7,v i)
  · exact (Odd36SixDetourDense.impossible G minimum margin stock P Q apart standard
      (fun i j ordered inside z adj=>detour
        ((oldSix% Erdos556External.Odd39SixDetour.reorder_nearly_complete)
          G P Q apart rich i j ordered inside z adj.1 adj.2))).elim
  have finite : (∑ i : Fin 7,v i)≤36 := by omega
  obtain ⟨n,parity⟩ := Odd39TripleFanPhysical.total_even G Q
  change (∑ i : Fin 7,v i)=2*n at parity
  let M := Odd36SixDetourMissing.missing G Q
  have capM := Odd36SixDetourMissing.card_exact G Q
  change 2*M.card+(∑ i : Fin 7,v i)=42 at capM
  have repeatWindow (h : Nat) (room : h+3≤6)
      (none : ¬Nonempty (FourRowNonconsecutive.Witnesses (row h room) 2))
      (i j : Fin 4) (ij : i<j) (z w : Z)
      (iz : row h room i z) (jz : row h room j z)
      (iw : row h room i w) (jw : row h room j w) : z=w := by
    by_cases near : i.val+1=j.val
    · exact (disjoint h room i j near z ⟨iz,jz⟩).elim
    by_contra different
    let sample (x : Fin 2) := if x=0 then z else w
    have finite (x : Fin 2) : x=0 ∨ x=1 := by omega
    have once : Function.Injective sample := by
      intro x y eq
      rcases finite x with rfl|rfl <;> rcases finite y with rfl|rfl
      · rfl
      · exact (different (by simpa [sample] using eq)).elim
      · exact (different (by simpa [sample] using eq.symm)).elim
      rfl
    apply none
    refine ⟨⟨i,j,by omega,sample,once,?_,?_⟩⟩
    · intro x
      rcases finite x with rfl|rfl
      · exact iz
      exact iw
    intro x
    rcases finite x with rfl|rfl
    · exact jz
    exact jw
  have noRepeat (D : Odd36SixDetourPlans.Plan) (side : Bool) (whereAt : Odd36SixDetourPlans.AtWindow D side)
      (i j : Fin 4) (ordered : i<j) (z w : Z)
      (iz : G.Adj (Q.vertex (Odd36SixDetourPlans.pick D side i)) z.val.val)
      (jz : G.Adj (Q.vertex (Odd36SixDetourPlans.pick D side j)) z.val.val)
      (iw : G.Adj (Q.vertex (Odd36SixDetourPlans.pick D side i)) w.val.val)
      (jw : G.Adj (Q.vertex (Odd36SixDetourPlans.pick D side j)) w.val.val) : z=w := by
    have localWindow (h : Nat) (room : h+3≤6)
        (none : ¬Nonempty (FourRowNonconsecutive.Witnesses (row h room) 2))
        (shape : ∀ k : Fin 4,(Odd36SixDetourPlans.pick D side k).val=h+k.val) : z=w := by
      have put (k : Fin 4) (x : Z)
          (edge : G.Adj (Q.vertex (Odd36SixDetourPlans.pick D side k)) x.val.val) :
          row h room k x := by
        have eq : Odd36SixDetourPlans.pick D side k = ⟨h+k.val,by have := k.isLt;omega⟩ :=
          Fin.ext (shape k)
        rw [eq] at edge
        exact edge
      exact repeatWindow h room none i j ordered z w
        (put i z iz) (put j z jz) (put i w iw) (put j w jw)
    rcases whereAt with first|last
    · exact localWindow 0 room0 noLeft first
    exact localWindow 3 room3 noRight last
  have blocked (D : Odd36SixDetourPlans.Plan) (valid : Odd36SixDetourPlans.Valid D)
      (free : ∀ e∈D.need,e∉M)
      (budget : (∑ i : Fin 7,v i)+v D.overlap+
        (Odd36SixDetourPlans.residue D false).card+(Odd36SixDetourPlans.residue D true).card≤41) : False := by
    have bill := Odd36SixDetourScore.bill G minimum margin P Q apart D valid free detour (noRepeat D)
    change 2*(p+22)≤(∑ i : Fin 7,u i)+u D.overlap+
      (∑ i : Fin 7,v i)+v D.overlap+
        (Odd36SixDetourPlans.residue D false).card+(Odd36SixDetourPlans.residue D true).card at bill
    have allP := contacts_total G P Q apart standard
    change (∑ i : Fin 7,u i)≤p+7 at allP
    have sparse : 2*u D.overlap≤p+2 := BicycleLengthBound.contacts_sparse G P standard (Q.vertex D.overlap)
      (fun i=>apart i D.overlap)
    omega
  by_cases exceptional : M=Odd36SixDetourPlans.oddTriangle
  · have free : ∀ e∈special.need,e∉M := by
      rw [exceptional]
      decide +kernel
    have specialValid : Odd36SixDetourPlans.Valid special := by decide +kernel
    have vThree : v 3≤4 := by
      have holes := Odd36SixDetourMissing.deficit G Q 3
      change v 3+Odd36SixDetourPlans.holes M 3≤6 at holes
      rw [exceptional] at holes
      have small : Odd36SixDetourPlans.holes Odd36SixDetourPlans.oddTriangle 3=2 := by decide
      omega
    have sumV : (∑ i : Fin 7,v i)=36 := by
      have three : Odd36SixDetourPlans.oddTriangle.card=3 := by decide
      rw [exceptional,three] at capM
      omega
    have leftScore := Odd36SixDetourScore.score G P Q apart special false specialValid free detour
      (noRepeat special false)
    have rightScore := Odd36SixDetourScore.score G P Q apart special true specialValid free detour
      (noRepeat special true)
    have leftBound := leftScore.1
    have rightBound := rightScore.1
    rw [Odd36SixDetourScore.sum_four] at leftBound rightBound
    change score 0 room0≤Fintype.card Z+1 at leftBound
    change score 3 room3≤Fintype.card Z+1 at rightBound
    rw [sum_seven] at sumV
    have rightHits (z : Z) : ∃ a : Fin 4,G.Adj (Q.vertex (Odd36SixDetourPlans.pick special true a)) z.val.val := by
      by_contra! missing
      have strict := rightScore.2 z missing
      rw [Odd36SixDetourScore.sum_four] at strict
      change score 3 room3<Fintype.card Z+1 at strict
      omega
    have oneNoOutside (z : Z) : ¬G.Adj (Q.vertex 1) z.val.val := by
      intro hit
      obtain ⟨a,edge⟩ := rightHits z
      let route (a : Fin 4) : List (Option (Fin 7)) :=
        (Odd36SixDetourPlans.lookupRoute special 1 (Odd36SixDetourPlans.pick special true a)).getD []
      have each : ∀ a : Fin 4,Odd36SixDetourPlans.OrderValid special 1
          (Odd36SixDetourPlans.pick special true a) (route a) := by decide +kernel
      exact detour (Odd36SixDetourRoutes.insert G P Q apart special free (each a) z hit edge)
    let vertex : Outside P := ⟨Q.vertex 1,fun j=>apart j 1⟩
    have detourDegree := minimum vertex.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart vertex,
      exterior_rows G P Q apart (fun _=>vertex) 0] at detourDegree
    letI : IsEmpty {z : Z // G.Adj (Q.vertex 1) z.val.val} :=
      ⟨fun z=>oneNoOutside z.val z.property⟩
    have zero : Fintype.card {z : Z // G.Adj (Q.vertex 1) z.val.val}=0 := Fintype.card_eq_zero
    change δ≤u 1+v 1+Fintype.card {z : Z // G.Adj (Q.vertex 1) z.val.val} at detourDegree
    have vOne : v 1≤4 := by
      have holes := Odd36SixDetourMissing.deficit G Q 1
      change v 1+Odd36SixDetourPlans.holes M 1≤6 at holes
      rw [exceptional] at holes
      have two : Odd36SixDetourPlans.holes Odd36SixDetourPlans.oddTriangle 1=2 := by decide
      omega
    have boundP : p=12 := by omega
    have boundMiddle : u 3=7 := by omega
    have closes : G.Adj (Q.vertex 1) (Q.vertex 2) := Q.step 1
    have common : G.Adj (Q.vertex 3) (Q.vertex 2) := (Q.step 2).symm
    have low : 2*(u 1+u 3)<p+6 := by
      by_contra! plenty
      exact standard (CommonNeighborExtension.extend_through_common
        (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e) P (Q.vertex 1) (Q.vertex 3) (Q.vertex 2)
        (fun eq=>(by decide : (1:Fin 7)≠3) (Q.injective eq))
        (fun i=>apart i 1) (fun i=>apart i 3) (fun i=>apart i 2) closes common.symm plenty)
    omega
  have atLeast : 3≤M.card := by omega
  have atMost : M.card≤6 := by omega
  have center : 2*M.card+Odd36SixDetourPlans.holes M 3≤12 := by
    have v3 := Odd36SixDetourMissing.deficit G Q 3
    change v 3+Odd36SixDetourPlans.holes M 3≤6 at v3
    omega
  obtain ⟨D,valid,free,pay⟩ := Odd36SixDetourPlans.choose M (Odd36SixDetourMissing.positive G Q)
    atLeast atMost center exceptional
  have loss := valid.2.2.2.2
  have deficit := Odd36SixDetourMissing.deficit G Q D.overlap
  change v D.overlap+Odd36SixDetourPlans.holes M D.overlap≤6 at deficit
  unfold Odd36SixDetourPlans.budget at pay
  exact (blocked D valid free (by omega)).elim

#print axioms recruit
end Erdos556External.Odd36SixDetourRecruit
