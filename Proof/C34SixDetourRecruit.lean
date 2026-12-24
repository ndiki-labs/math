module
public meta import Lean.PrivateName
import all C34SixCenter
import all FourRowNoDoubleFan
import all Odd36SixDetourScore
import all C34SixDetourStock
import all CroppedUnorderedGapBudget
import all Odd36SixDetourMissing

namespace Erdos556External.C34SixDetourRecruit

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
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

theorem recruit {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 5≤surplus) (long : 14≤p) (floor : 24≤δ) (stock : 30≤δ+surplus) (roof : p≤31) (slack : 16≤p ∨ Fintype.card V+6≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    ∃ h : Nat,∃ room : h+3≤6,Nonempty (FourRowNonconsecutive.Witnesses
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
  by_contra! noFan
  have paid (h : Nat) (room : h+3≤6) : score h room≤Fintype.card Z+2 :=
    FourRowNoDoubleFan.score_le G P Q apart detour h room (fun witness=>(noFan h room).false (Classical.choice witness))
  have left := paid 0 room0
  have right := paid 3 room3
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
  have all := CroppedUnorderedGapBudget.selected_injective G P Q apart standard
    (id : Fin 7→Fin 7) (fun _ _ eq=>eq)
  change (∑ j : Fin 7,u j)+(p+7)/8≤p+7 at all
  rw [sum_seven] at all
  have shortWeighted (same : p=16) : u 0+u 1+u 2+u 3+u 4+u 5+u 6+u 3≤29 := by
    by_cases full : u 3=9
    · have missing2 : u 2=0 :=
        C34SixCenter.zero_of_nine G P same standard (Q.vertex 3) (Q.vertex 2)
          (fun i=>apart i 3) (fun i=>apart i 2) full (Q.step 2).symm
      have missing4 : u 4=0 :=
        C34SixCenter.zero_of_nine G P same standard (Q.vertex 3) (Q.vertex 4)
          (fun i=>apart i 3) (fun i=>apart i 4) full (Q.step 3)
      let selected (i : Fin 5) : Fin 7 := ([0,1,3,5,6] : List (Fin 7))[i.val]
      have once : Function.Injective selected := by decide +kernel
      have paid := CroppedUnorderedGapBudget.selected_injective G P Q apart standard selected once
      change (∑ i : Fin 5,u (selected i))+(p+7)/6≤p+7 at paid
      have allFive : (Finset.univ : Finset (Fin 5))={0,1,2,3,4} := by decide
      rw [allFive] at paid
      simp [selected,Finset.sum_insert,←Nat.add_assoc] at paid
      omega
    omega
  have weighted : 25≤(∑ i : Fin 7,v i)+v 3 := by
    rw [sum_seven]
    by_cases same : p=16
    · have gain := shortWeighted same
      omega
    rcases slack with late|dense <;> omega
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
  have localized (h : Nat) (room : h+3≤6)
      (none : ¬Nonempty (FourRowNonconsecutive.Witnesses (row h room) 2))
      (i j : Fin 7) (sorted : i<j) (low : h ≤ i.val) (high : j.val≤h+3)
      (z w : Z) (iz : G.Adj (Q.vertex i) z.val.val) (jz : G.Adj (Q.vertex j) z.val.val)
      (iw : G.Adj (Q.vertex i) w.val.val) (jw : G.Adj (Q.vertex j) w.val.val) : z=w := by
    have orderIJ : i.val < j.val := sorted
    let a : Fin 4 := ⟨i.val-h,by omega⟩
    let b : Fin 4 := ⟨j.val-h,by omega⟩
    have ai : (⟨h+a.val,by have t:=a.isLt; omega⟩ : Fin 7)=i := Fin.ext (by dsimp [a];omega)
    have bj : (⟨h+b.val,by have t:=b.isLt; omega⟩ : Fin 7)=j := Fin.ext (by dsimp [b];omega)
    have first (x : Z) (e : G.Adj (Q.vertex i) x.val.val) : row h room a x := by
      change G.Adj (Q.vertex ⟨h+a.val,_⟩) x.val.val
      rwa [ai]
    have last (x : Z) (e : G.Adj (Q.vertex j) x.val.val) : row h room b x := by
      change G.Adj (Q.vertex ⟨h+b.val,_⟩) x.val.val
      rwa [bj]
    exact repeatWindow h room none a b (by change i.val-h < j.val-h; omega) z w
      (first z iz) (last z jz) (first w iw) (last w jw)
  let M := Odd36SixDetourMissing.missing G Q
  have exactSize := Odd36SixDetourMissing.card_exact G Q
  change 2*M.card+(∑ i : Fin 7,v i)=42 at exactSize
  have deficit := Odd36SixDetourMissing.deficit G Q 3
  change v 3+Odd36SixDetourPlans.holes M 3≤6 at deficit
  have small : M.card≤11 := by omega
  have screened : Odd29SixDetourStock9.Screen M := by
    constructor
    · omega
    intro h
    let room : h.val+3≤6 := by have hi:=h.isLt;omega
    let index := Odd29SixDetourStock9.windowSlot h
    have scoreBound := paid h.val room
    let E := T.window (D:=3) ⟨h.val,by omega⟩
    have contactsBound : fourSum (fun i=>contacts P (A h.val room i).val)+(p+4)/5≤p+4 := by
      have cropped := CroppedUnorderedGapBudget.selected_injective G P (forgetOutside P E)
        (fun i j=>(E.vertex j).property i) standard (id : Fin 4→Fin 4) (fun _ _ eq=>eq)
      change (∑ i : Fin 4,contacts P (A h.val room i).val)+(p+4)/5≤p+4 at cropped
      rw [Odd36SixDetourScore.sum_four] at cropped
      exact cropped
    have counted := split h.val room
    let deg (i : Fin 4) := contacts Q (Q.vertex (index i))
    have sumBound : 4*δ+(p+4)/5≤p+4+(∑ i : Fin 4,deg i)+score h.val room := by
      have four : fourSum deg=(∑ i : Fin 4,deg i) := (Odd36SixDetourScore.sum_four deg).symm
      change 4*δ≤fourSum (fun i=>contacts P (A h.val room i).val)+fourSum deg+score h.val room at counted
      rw [four] at counted
      omega
    have all := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 4)))
      (fun i _=>Odd36SixDetourMissing.deficit G Q (index i))
    change (∑ i : Fin 4,(deg i+Odd36SixDetourPlans.holes M (index i)))≤∑ _ : Fin 4,6 at all
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Nat.nsmul_eq_mul,Nat.reduceMul] at all
    change (∑ i : Fin 4,Odd36SixDetourPlans.holes M (index i))≤14
    rcases slack with late|dense <;> omega
  exact C34SixDetourStock.impossible G minimum margin six floor stock long roof P Q apart standard detour small screened
    (fun h good i j ordered low high z w zi zj wi wj=>by
      have hBound : h.val≤3 := good
      have room : h.val+3≤6 := by omega
      exact localized h.val room (fun many=>(noFan h.val room).false (Classical.choice many))
        i j ordered low high z w zi zj wi wj)

#print axioms recruit
end Erdos556External.C34SixDetourRecruit
