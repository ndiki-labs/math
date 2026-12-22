module
import all C16Rows
import all C16SparseTally
namespace Erdos556External.C14FourCenter
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open ThreeSegmentFan (Exterior)
open PathDoubleSweep (contacts)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u

private theorem skip {S : Type u} [Fintype S] {n : Nat} (f : S→Nat)
    (once : Function.Injective f) (hi : ∀ a,f a≤n) (miss : Nat) (fit : miss≤n)
    (absent : ∀ a,f a≠miss) : Fintype.card S≤n := by
  let send (a : S) : Fin n := ⟨if f a<miss then f a else f a-1,by
    have := hi a
    have := absent a
    split <;> omega⟩
  have injective : Function.Injective send := by
    intro a b eq
    apply once
    have := absent a
    have := absent b
    have same := congrArg Fin.val eq
    dsimp [send] at same
    split_ifs at same <;> omega
  have count := Fintype.card_le_of_injective send injective
  rwa [Fintype.card_fin] at count

theorem find {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 10≤δ) (roof : p≤11)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (start finish : Fin (p+1)) (sep : start.val+6=finish.val ∨ (p=11 ∧ start.val+7=finish.val))
    (enter : G.Adj (P.vertex start) (Q.vertex 0)) (leave : G.Adj (Q.vertex 4) (P.vertex finish))
    (standard : ¬Extends P) : ∃ y : Exterior P Q apart,G.Adj (Q.vertex 2) y.val.val := by
  classical
  let B := {j : Fin (p+1) // G.Adj (Q.vertex 2) (P.vertex j)}
  have independent (a b : B) (eq : a.val.val+1=b.val.val) : False :=
    standard (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) P
      (Q.vertex 2) (fun k=>apart k 2) a.val b.val eq a.property b.property)
  have miss (a : B) : a.val.val/2≠(start.val+3)/2 := by
    intro eq
    have pos : start.val+2≤a.val.val ∧ a.val.val≤start.val+4 := by omega
    by_cases early : a.val.val≤start.val+3
    · let T := Q.window (D:=2) ⟨0,by decide⟩
      have clear (i j) : P.vertex i≠T.vertex j := apart _ ⟨0+j.val,by have:=j.isLt;omega⟩
      exact standard (C16FanGrowth.bridge (upper:=2) P T clear start a.val (by omega)
        (by omega) (by omega) enter a.property)
    let T := Q.window (D:=2) ⟨2,by decide⟩
    have clear (i j) : P.vertex i≠T.vertex j := apart _ ⟨2+j.val,by have:=j.isLt;omega⟩
    exact standard (C16FanGrowth.bridge (upper:=2) P T clear a.val finish (by omega)
      (by omega) (by omega) a.property.symm leave)
  have onP : contacts P (Q.vertex 2)≤5 := by
    change Fintype.card B≤5
    apply skip (fun a : B=>a.val.val/2) _ _ ((start.val+3)/2) _ miss
    · intro a b eq
      change a.val.val/2=b.val.val/2 at eq
      by_cases prev : a.val.val+1=b.val.val
      · exact (independent a b prev).elim
      by_cases next : b.val.val+1=a.val.val
      · exact (independent b a next).elim
      exact Subtype.ext (Fin.ext (by omega))
    · intro a
      have := a.val.isLt
      omega
    have := finish.isLt
    omega
  have onQ : contacts Q (Q.vertex 2)≤4 := by
    let A := {j : Fin 5 // G.Adj (Q.vertex 2) (Q.vertex j)}
    change Fintype.card A≤4
    apply skip (fun a : A=>a.val.val) (fun _ _ eq=>Subtype.ext (Fin.ext eq))
      (fun a=>by have:=a.val.isLt;omega) 2 (by decide)
    intro a eq
    have edge := a.property
    rw [show a.val=2 from Fin.ext eq] at edge
    exact G.irrefl edge
  let x : Outside P := ⟨Q.vertex 2,fun j=>apart j 2⟩
  have lo := minimum x.val
  rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
    exterior_rows G P Q apart (fun _=>x) 0] at lo
  let A := {z : Exterior P Q apart // G.Adj (Q.vertex 2) z.val.val}
  change δ≤contacts P (Q.vertex 2)+contacts Q (Q.vertex 2)+Fintype.card A at lo
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card A by omega)
  exact ⟨a.val,a.property⟩

#print axioms find
end Erdos556External.C14FourCenter
