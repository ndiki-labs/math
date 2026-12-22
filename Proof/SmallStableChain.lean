module
import all SmallStablePools
namespace Erdos556External.SmallStablePools
open Erdos556 CommonNeighbourPools DistinctRepresentatives
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

theorem close {N m : Nat} (seven : 7≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red : Fin 3)
    (A B : List (Fin N)) (nd : A.Nodup) (fy : B.Nodup)
    (room : m+1≤A.length) (many : 2*m≤B.length) (limit : Limited colour red A B)
    (pools : ∀ x∈B,∀ y∈B,m-1≤(common A colour red x y).length)
    (apart : ∀ x∈B,∀ z∈A,x≠z)
    (u v : Fin N) (hu : ∀ z∈A,u≠z) (hv : v∈B) (diff : u≠v)
    (firstPool : ∀ y∈B,1≤(common A colour red u y).length)
    (edge : colour u v=red) : MonochromaticCycle (2*m+1) colour := by
  classical
  let free:=available B [u,v]
  have count : B.length≤free.length+2 := available_budget B [u,v] fy
  have inc : free⊆B := fun _ h=>((mem_available _ _ _).mp h).1
  have sub : Limited colour red A free := fun x hx=>limit x (inc hx)
  obtain ⟨a,ha,b,hb,ab,jointly⟩:=joint (m:=m) colour red A free nd (fy.filter _) room (by omega) sub
  have off (x) (hx : x∈free) : x≠u ∧ x≠v := by
    have := ((mem_available _ _ _).mp hx).2
    simpa using this
  let rest:=available B [u,a]
  have restCount : B.length≤rest.length+2 := available_budget B [u,a] fy
  have bR : b∈rest := (mem_available _ _ _).mpr ⟨inc hb,by simp [(off b hb).1,ab.symm]⟩
  have vR : v∈rest := (mem_available _ _ _).mpr ⟨hv,by simp [diff.symm,(off a ha).2.symm]⟩
  obtain ⟨tail,tailND,tailSize,tailIn,tailFirst,tailLast⟩:=UniformAlternating.prescribed_order
    rest (fy.filter _) (m-1) (by omega) (by omega) b v bR vR (off b hb).2
  have noTail (x) (h : x∈tail) : x≠u ∧ x≠a := by
    have := ((mem_available _ _ _).mp (tailIn h)).2
    simpa using this
  let seq:=u::a::tail
  have size : seq.length=m+1 := by simp only [seq,List.length_cons,tailSize];omega
  have seqND : seq.Nodup := List.nodup_cons.mpr
    ⟨fun h=>(List.mem_cons.mp h).elim (off a ha).1.symm (fun e=>(noTail u e).1 rfl),
      List.nodup_cons.mpr ⟨fun e=>(noTail a e).2 rfl,tailND⟩⟩
  let O (i : Fin (m+1)) := seq[i.val]'(by omega)
  have injective : Function.Injective O := fun i j h=>Fin.ext (seqND.eq_of_getElem_eq _ _ h)
  have one : O ⟨0,by omega⟩=u := rfl
  have two : O ⟨1,by omega⟩=a := rfl
  have three : O ⟨2,by omega⟩=b := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at tailFirst
    exact Option.some.inj tailFirst
  have terminal : O ⟨m,by omega⟩=v := by
    have actual : seq.getLast?=some v := by
      have notEmpty : tail≠[] := by intro h; simp [h] at tailSize;omega
      cases tail with
      | nil => contradiction
      | cons x xs => exact tailLast
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at actual
    simpa only [size,Nat.add_sub_cancel] using Option.some.inj actual
  have inside (i : Fin (m+1)) (nz : i.val≠0) : O i∈B := by
    have h : O i∈seq := List.getElem_mem _
    rcases List.mem_cons.mp h with eq|other
    · exact (nz (congrArg Fin.val (injective (eq.trans one.symm)))).elim
    rcases List.mem_cons.mp other with eq|old
    · exact eq.symm ▸ inc ha
    exact ((mem_available _ _ _).mp (tailIn old)).1
  have outside (i : Fin (m+1)) (x) (hx : x∈A) : O i≠x := by
    by_cases z : i.val=0
    · have h : i=⟨0,by omega⟩:=Fin.ext z
      exact h.symm ▸ (show O ⟨0,by omega⟩≠x from hu x hx)
    exact apart _ (inside i z) x hx
  let choices (i : Fin ((m+1)-1)) := common A colour red (O ⟨i.val,by omega⟩) (O ⟨i.val+1,by omega⟩)
  have feasible (i : Fin ((m+1)-1)) :
      (if i.val=0 then 1 else if i.val=1 then (m+1)-1 else (m+1)-1-1)≤(choices i).length := by
    by_cases z : i.val=0
    · have h : i=⟨0,by omega⟩:=Fin.ext z
      rw [h]
      exact firstPool a (inc ha)
    by_cases o : i.val=1
    · have h : i=⟨1,by omega⟩:=Fin.ext o
      rw [h]
      change m≤(common A colour red (O ⟨1,by omega⟩) (O ⟨2,by omega⟩)).length
      rwa [two,three]
    simp only [z,o,ite_false,Nat.add_sub_cancel]
    exact pools _ (inside ⟨i.val,by omega⟩ z) _ (inside ⟨i.val+1,by omega⟩ (Nat.succ_ne_zero _))
  obtain ⟨anchors,distinct,inA⟩ := select_joint ((m+1)-1) (by omega) choices
    (fun _=>common_distinct _ _ _ _ _ nd) feasible
  let path : OddReturn.ReservedChain (fun x y=>colour x y=red) (m+1) :=
    { witness := O
      anchor := anchors
      witnessesDistinct := injective
      anchorsDistinct := distinct
      disjoint := fun i j=>outside i _ ((mem_common _ _ _ _ _ _).mp (inA j)).1
      enter := fun i=>(common_transition _ _ symmetric _ _ _ _ (inA i)).1
      leave := fun i=>(common_transition _ _ symmetric _ _ _ _ (inA i)).2 }
  have closing : colour (path.path.vertex ⟨(2*(m+1)-1)-1,by omega⟩)
      (path.path.vertex ⟨0,by omega⟩)=red := by
    have endEq : (2*(m+1)-1)-1=2*(m+1)-2 := by omega
    simp only [endEq]
    rw [path.last (by omega),path.first (by omega)]
    change colour (O ⟨m,by omega⟩) (O ⟨0,by omega⟩)=red
    rw [terminal,one,symmetric,edge]
  have actual := UniformAlternating.close_simple_path colour red (by omega) path.path closing
  simpa only [show 2*(m+1)-1=2*m+1 by omega] using actual

#print axioms close
end Erdos556External.SmallStablePools
