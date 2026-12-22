module
public meta import Lean.PrivateName
import all Odd37SixDetourScore
import all Odd37SixDetourDense

namespace Erdos556External.Odd37SixDetourRecruit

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

theorem recruit {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+15≤4*δ) (long : 12≤p) (stock : 11≤δ)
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
  have weighted : 38≤(∑ i : Fin 7,v i)+v 3 := by
    rw [sum_seven]
    omega
  by_cases rich : 37≤(∑ i : Fin 7,v i)
  · exact (Odd37SixDetourDense.impossible G minimum margin stock P Q apart standard
      (fun i j ordered inside z adj=>detour
        ((oldSix% Erdos556External.Odd39SixDetour.reorder_nearly_complete)
          G P Q apart rich i j ordered inside z adj.1 adj.2))).elim
  have finite : (∑ i : Fin 7,v i)≤36 := by omega
  obtain ⟨n,parity⟩ := Odd39TripleFanPhysical.total_even G Q
  change (∑ i : Fin 7,v i)=2*n at parity
  let M := Odd37SixDetourMissing.missing G Q
  have capM := Odd37SixDetourMissing.card_bound G Q
  change 2*M.card+(∑ i : Fin 7,v i)≤42 at capM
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
  have blocked (D : Odd37SixDetourPlans.Plan) (valid : Odd37SixDetourPlans.Valid D)
      (free : ∀ e∈D.need,e∉M)
      (budget : (∑ i : Fin 7,v i)+v D.overlap+
        (Odd37SixDetourPlans.residue D false).card+(Odd37SixDetourPlans.residue D true).card≤43) : False := by
    have noRepeat (side : Bool) (whereAt : Odd37SixDetourPlans.AtWindow D side)
        (i j : Fin 4) (ordered : i<j) (z w : Z)
        (iz : G.Adj (Q.vertex (Odd37SixDetourPlans.pick D side i)) z.val.val)
        (jz : G.Adj (Q.vertex (Odd37SixDetourPlans.pick D side j)) z.val.val)
        (iw : G.Adj (Q.vertex (Odd37SixDetourPlans.pick D side i)) w.val.val)
        (jw : G.Adj (Q.vertex (Odd37SixDetourPlans.pick D side j)) w.val.val) : z=w := by
      have localWindow (h : Nat) (room : h+3≤6)
          (none : ¬Nonempty (FourRowNonconsecutive.Witnesses (row h room) 2))
          (shape : ∀ k : Fin 4,(Odd37SixDetourPlans.pick D side k).val=h+k.val) : z=w := by
        have put (k : Fin 4) (x : Z)
            (edge : G.Adj (Q.vertex (Odd37SixDetourPlans.pick D side k)) x.val.val) :
            row h room k x := by
          have eq : Odd37SixDetourPlans.pick D side k = ⟨h+k.val,by have := k.isLt;omega⟩ :=
            Fin.ext (shape k)
          rw [eq] at edge
          exact edge
        exact repeatWindow h room none i j ordered z w
          (put i z iz) (put j z jz) (put i w iw) (put j w jw)
      rcases whereAt with first|last
      · exact localWindow 0 room0 noLeft first
      exact localWindow 3 room3 noRight last
    have bill := Odd37SixDetourScore.bill G minimum margin P Q apart D valid free detour noRepeat
    change 2*(p+23)≤(∑ i : Fin 7,u i)+u D.overlap+
      (∑ i : Fin 7,v i)+v D.overlap+
        (Odd37SixDetourPlans.residue D false).card+(Odd37SixDetourPlans.residue D true).card at bill
    have allP := contacts_total G P Q apart standard
    change (∑ i : Fin 7,u i)≤p+7 at allP
    have sparse : 2*u D.overlap≤p+2 := BicycleLengthBound.contacts_sparse G P standard (Q.vertex D.overlap)
      (fun i=>apart i D.overlap)
    omega
  have cases : (∑ i : Fin 7,v i)=36 ∨ (∑ i : Fin 7,v i)=34 ∨ (∑ i : Fin 7,v i)=32 := by omega
  rcases cases with chain36|chain34|chain32
  · obtain ⟨D,valid,free,loss⟩ := Odd37SixDetourPlans.chooseThree M (by omega)
    have peak := vBound D.overlap
    rcases loss with small|⟨center,one,two⟩
    · exact (blocked D valid free (by omega)).elim
    have reduced := Odd37SixDetourMissing.overlap_bound G Q one two
    change v 3≤4 at reduced
    have loss := valid.2.2.2.2
    exact (blocked D valid free (by rw [center];omega)).elim
  · obtain ⟨D,valid,free⟩ := Odd37SixDetourPlans.chooseFour M (by omega)
    have loss := valid.2.2.2.2
    have peak := vBound D.overlap
    exact (blocked D valid free (by omega)).elim
  have center : v 3=6 := by omega
  have full (i : Fin 7) (different : i≠3) : G.Adj (Q.vertex 3) (Q.vertex i) :=
    (oldSix% Erdos556External.Odd39SixDetour.contact_complete) G Q 3 i different.symm center
  obtain ⟨D,valid,free⟩ := Odd37SixDetourPlans.chooseFive M (by omega)
    (Odd37SixDetourMissing.offCenter G Q full)
  have loss := valid.2.2.2.2
  have peak := vBound D.overlap
  exact (blocked D valid free (by omega)).elim

#print axioms recruit
end Erdos556External.Odd37SixDetourRecruit
