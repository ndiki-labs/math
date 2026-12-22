module
import all C32Q3SortedChoose
import all Erdos556External.CommonNeighborExtension

namespace Erdos556External.C28JoinedPairContacts
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open Odd29ContactBlocks
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
universe u

private def row (a : Fin 2) : Fin 4 := ⟨a.val,by have top:=a.isLt;omega⟩

private def conflict : Conflict := fun a b d=>
  if a=b then decide (d=1) else decide (d≤4)

private def labels (width : Nat) : List (Label width) :=
  (List.finRange 2).flatMap fun a=>(List.finRange width).map fun i=>(row a,i)

private theorem first_board : C32Q3SortedChoose.possible conflict 5 (labels 8)=false := by
  decide +kernel

private theorem last_board : C32Q3SortedChoose.possible conflict 6 (labels 10)=false := by
  decide +kernel

private theorem bounded {w cap : Nat} (checked : C32Q3SortedChoose.possible conflict (cap+1) (labels w)=false)
    (D : Finset (Label w)) (inside : ∀ a∈D,a∈labels w)
    (pairs : ∀ a∈D,∀ b∈D,a≠b → near conflict a b=true) :
    D.card≤cap := by
  classical
  by_contra! extra
  obtain ⟨S,sub,count⟩ := Finset.exists_subset_card_eq (n:=cap+1) (s:=D) (by omega)
  have yes := C32Q3SortedChoose.succeeds conflict (labels w) S
    (fun a mem=>inside a (sub mem)) (fun a ha b hb ne=>pairs a (sub ha) b (sub hb) ne)
  rw [count,checked] at yes
  contradiction

def Routes {V : Type u} {p m : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1)) (W : Fin m → V) : Prop :=
  ∀ a b,a≠b → ∀ r : Nat,1≤r → r≤3 →
    ∃ Q : Path G.Adj (r+1),Q.vertex 0=W a ∧ Q.vertex (Fin.last r)=W b ∧
      ∀ i j,P.vertex i≠Q.vertex j

theorem contact_gap {V : Type u} {p m : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (W : Fin m → V) (off : ∀ a i,P.vertex i≠W a) (routes : Routes G P W)
    (absent : ¬Extends P) {a b : Fin m} {i j : Fin (p+1)} (early : i.val<j.val)
    (left : G.Adj (W a) (P.vertex i)) (right : G.Adj (W b) (P.vertex j)) :
    2≤j.val-i.val ∧ (a≠b → 5≤j.val-i.val) := by
  by_cases eq : a=b
  · subst b
    refine ⟨?_,by simp⟩
    by_contra! adjacent
    exact absent (CommonNeighborExtension.consecutive (fun _ _ h=>h.symm)
      P (W a) (off a) i j (by omega) left right)
  have far : 5≤j.val-i.val := by
    by_contra! short
    let r := min 3 (j.val-i.val)
    obtain ⟨Q,first,last,apart⟩ := routes a b eq r (by unfold r;omega) (by unfold r;omega)
    have start : G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩) := by
      rw [show Q.vertex ⟨0,by omega⟩=W a from first]
      exact left.symm
    have finish : G.Adj (Q.vertex ⟨r,by omega⟩) (P.vertex j) := by
      rw [show Q.vertex ⟨r,by omega⟩=W b from last]
      exact right
    exact absent (bridge_detour P Q apart i j early (by unfold r;omega)
      (by unfold r;omega) start finish)
  exact ⟨by omega,fun _=>far⟩

theorem contacts_bound {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (W : Fin 2 → V) (off : ∀ a i,P.vertex i≠W a)
    (routes : Routes G P W) (absent : ¬Extends P) (roof : p≤25) :
    contacts P (W 0)+contacts P (W 1)≤13 := by
  classical
  have allowed {a b : Fin 2} {i j : Fin (p+1)} (early : i.val<j.val)
      (left : G.Adj (W a) (P.vertex i)) (right : G.Adj (W b) (P.vertex j)) :
      conflict (row a) (row b) (j.val-i.val)=false := by
    obtain ⟨separate,far⟩ := contact_gap G P W off routes absent early left right
    by_cases eq : a=b
    · subst b
      simp [conflict,show j.val-i.val≠1 by omega]
    have rowNe : row a≠row b := fun same=>eq (Fin.ext (congrArg (fun t : Fin 4=>t.val) same))
    simp [conflict,rowNe,show ¬j.val-i.val≤4 by have good:=far eq;omega]
  let C := {a : Fin 2×Fin (p+1) // G.Adj (W a.1) (P.vertex a.2)}
  let tile (w low : Nat) : Finset C :=
    Finset.univ.filter (fun a=>low≤a.val.2.val ∧ a.val.2.val<low+w)
  have pay (w cap low : Nat)
      (checked : C32Q3SortedChoose.possible conflict (cap+1) (labels w)=false) :
      (tile w low).card≤cap := by
    let image (x : tile w low) : Label w :=
      ⟨row x.val.val.1,⟨x.val.val.2.val-low,by
        have fits := (Finset.mem_filter.mp x.property).2
        change low≤x.val.val.2.val ∧ x.val.val.2.val<low+w at fits
        omega⟩⟩
    have once : Function.Injective image := by
      intro x y eq
      have rx := (Finset.mem_filter.mp x.property).2
      have ry := (Finset.mem_filter.mp y.property).2
      change low≤x.val.val.2.val ∧ x.val.val.2.val<low+w at rx
      change low≤y.val.val.2.val ∧ y.val.val.2.val<low+w at ry
      have a := congrArg (fun z : Label w=>z.1.val) eq
      have b := congrArg (fun z : Label w=>z.2.val) eq
      change x.val.val.1.val=y.val.val.1.val at a
      change x.val.val.2.val-low=y.val.val.2.val-low at b
      exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext a) (Fin.ext (by omega))))
    let sent := Finset.univ.map ⟨image,once⟩
    have bound : sent.card≤cap := by
      apply bounded checked sent
      · intro a ha
        obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp ha
        exact List.mem_flatMap.mpr
          ⟨x.val.val.1,List.mem_finRange _,List.mem_map.mpr ⟨(image x).2,List.mem_finRange _,rfl⟩⟩
      intro a ha b hb _
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hb
      have rx := (Finset.mem_filter.mp x.property).2
      have ry := (Finset.mem_filter.mp y.property).2
      change low≤x.val.val.2.val ∧ x.val.val.2.val<low+w at rx
      change low≤y.val.val.2.val ∧ y.val.val.2.val<low+w at ry
      change near conflict (image x) (image y)=true
      unfold near
      split
      · rename_i earlier
        change x.val.val.2.val-low < y.val.val.2.val-low at earlier
        have gap : y.val.val.2.val-low-(x.val.val.2.val-low)=y.val.val.2.val-x.val.val.2.val := by omega
        simp only [image,gap,allowed (by omega) x.val.property y.val.property,Bool.not_false]
      split
      · rename_i earlier
        change y.val.val.2.val-low < x.val.val.2.val-low at earlier
        have gap : x.val.val.2.val-low-(y.val.val.2.val-low)=x.val.val.2.val-y.val.val.2.val := by omega
        simp only [image,gap,allowed (by omega) y.val.property x.val.property,Bool.not_false]
      rfl
    simpa [sent] using bound
  have left := pay 8 4 0 first_board
  have middle := pay 8 4 8 first_board
  have right := pay 10 5 16 last_board
  have cover : (Finset.univ : Finset C)⊆(tile 8 0∪tile 8 8)∪tile 10 16 := by
    intro x _
    have top := x.val.2.isLt
    simp only [tile,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  have count := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have room := Finset.card_union_le (tile 8 0) (tile 8 8)
  rw [Finset.card_univ] at count
  let Data := Σ a : Fin 2,{i : Fin (p+1) // G.Adj (W a) (P.vertex i)}
  let convert : Data ≃ C :=
    ⟨fun z=>⟨(z.1,z.2.val),z.2.property⟩,fun z=>⟨z.val.1,⟨z.val.2,z.property⟩⟩,
      by rintro ⟨a,i,h⟩;rfl,by rintro ⟨⟨a,i⟩,h⟩;rfl⟩
  have exactCount := Fintype.card_congr convert
  dsimp only [Data] at exactCount
  have both : (Finset.univ : Finset (Fin 2))={0,1} := by decide
  rw [Fintype.card_sigma] at exactCount
  simp [both] at exactCount
  change contacts P (W 0)+contacts P (W 1)=Fintype.card C at exactCount
  omega

#print axioms contacts_bound
end Erdos556External.C28JoinedPairContacts
