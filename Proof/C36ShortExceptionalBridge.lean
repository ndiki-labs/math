module
import all C36ShortFourRows
import all C36PathGrowth

namespace Erdos556External.C36ShortExceptionalBridge
open SimpleGraph Erdos556.OddWindows TwoPathExtension
set_option autoImplicit false
universe u

theorem from_x {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (long : 3≤p) (x y w b : Outside P) (difference : x.val≠y.val)
    (first : G.Adj (P.vertex 0) x.val) (last : G.Adj y.val (P.vertex ⟨3,by omega⟩))
    (right : C36ShortFourRows.Right G P long y b)
    (xb : x.val≠b.val) (wy : w.val≠y.val) (byDifferent : b.val≠y.val)
    (xwEdge : G.Adj x.val w.val) (wbEdge : G.Adj w.val b.val) : C36PathGrowth.ExtendsShort P := by
  let endpoint : Fin (p+1) := ⟨3,by omega⟩
  let second : Fin (p+1) := ⟨2,by omega⟩
  obtain ⟨v,kind,bv,ve⟩ : ∃ v,(v=y.val ∨ v=P.vertex second) ∧
      G.Adj b.val v ∧ G.Adj v (P.vertex endpoint) := by
    rcases right with right|right
    · exact ⟨P.vertex second,Or.inr rfl,right.symm,P.step ⟨2,by omega⟩⟩
    exact ⟨y.val,Or.inl rfl,right.symm,last⟩
  have old (i : Fin (p+1)) (ne : i.val≠2) : P.vertex i≠v := by
    rcases kind with rfl|rfl
    · exact y.property i
    exact fun same=>ne (congrArg Fin.val (P.injective same))
  have new (z : Outside P) (ne : z.val≠y.val) : z.val≠v := by
    rcases kind with rfl|rfl
    · exact ne
    exact (z.property second).symm
  have firstLast : P.vertex 0≠P.vertex endpoint := fun eq=>
    (by decide : (0 : Nat)≠3) (congrArg Fin.val (P.injective eq))
  let route := [P.vertex 0,x.val,w.val,b.val,v,P.vertex endpoint]
  have once : route.Nodup := by
    simp [route,List.nodup_cons,x.property,w.property,b.property,firstLast,
      old 0 (by change 0≠2;decide),(old endpoint (by change 3≠2;decide)).symm,
      fun i=>(x.property i).symm,fun i=>(w.property i).symm,fun i=>(b.property i).symm,
      G.ne_of_adj xwEdge,G.ne_of_adj wbEdge,xb,new x difference,new w wy,new b byDifferent]
  have chain : Erdos556Splices.Chain G.Adj route :=
    .cons first (.cons xwEdge (.cons wbEdge (.cons bv (.cons ve (.single _)))))
  let T : Path G.Adj 6 := Erdos556.IndexedPaths.ofList route ⟨once,chain⟩ rfl
  apply C36PathGrowth.replace_prefix long (by decide : 4≤5) (by decide : 5≤7) P T rfl rfl
  intro i high j equal
  have mem : T.vertex j∈route := List.getElem_mem _
  simp only [route,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h
  · have same := congrArg Fin.val (P.injective (equal.trans h))
    change i.val=0 at same
    omega
  · exact x.property i (equal.trans h)
  · exact w.property i (equal.trans h)
  · exact b.property i (equal.trans h)
  · exact old i (by omega) (equal.trans h)
  have same := congrArg Fin.val (P.injective (equal.trans h))
  dsimp [endpoint] at same
  omega

theorem to_y {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (long : 3≤p) (x y a z : Outside P) (difference : x.val≠y.val)
    (first : G.Adj (P.vertex 0) x.val) (last : G.Adj y.val (P.vertex ⟨3,by omega⟩))
    (left : C36ShortFourRows.Left G P long x a)
    (xa : x.val≠a.val) (xz : x.val≠z.val) (ay : a.val≠y.val)
    (azEdge : G.Adj a.val z.val) (zyEdge : G.Adj z.val y.val) : C36PathGrowth.ExtendsShort P := by
  let endpoint : Fin (p+1) := ⟨3,by omega⟩
  let firstIndex : Fin (p+1) := ⟨1,by omega⟩
  obtain ⟨u,kind,pu,ua⟩ : ∃ u,(u=x.val ∨ u=P.vertex firstIndex) ∧
      G.Adj (P.vertex 0) u ∧ G.Adj u a.val := by
    rcases left with left|left
    · exact ⟨x.val,Or.inl rfl,first,left⟩
    exact ⟨P.vertex firstIndex,Or.inr rfl,P.step ⟨0,by omega⟩,left⟩
  have old (i : Fin (p+1)) (ne : i.val≠1) : P.vertex i≠u := by
    rcases kind with rfl|rfl
    · exact x.property i
    exact fun same=>ne (congrArg Fin.val (P.injective same))
  have new (z : Outside P) (ne : x.val≠z.val) : u≠z.val := by
    rcases kind with rfl|rfl
    · exact ne
    exact z.property firstIndex
  have firstLast : P.vertex 0≠P.vertex endpoint := fun eq=>
    (by decide : (0 : Nat)≠3) (congrArg Fin.val (P.injective eq))
  let route := [P.vertex 0,u,a.val,z.val,y.val,P.vertex endpoint]
  have once : route.Nodup := by
    simp [route,List.nodup_cons,a.property,z.property,y.property,firstLast,
      old 0 (by change 0≠1;decide),(old endpoint (by change 3≠1;decide)).symm,
      fun i=>(a.property i).symm,fun i=>(z.property i).symm,fun i=>(y.property i).symm,
      G.ne_of_adj azEdge,G.ne_of_adj zyEdge,ay,new a xa,new z xz,new y difference]
  have chain : Erdos556Splices.Chain G.Adj route :=
    .cons pu (.cons ua (.cons azEdge (.cons zyEdge (.cons last (.single _)))))
  let T : Path G.Adj 6 := Erdos556.IndexedPaths.ofList route ⟨once,chain⟩ rfl
  apply C36PathGrowth.replace_prefix long (by decide : 4≤5) (by decide : 5≤7) P T rfl rfl
  intro i high j equal
  have mem : T.vertex j∈route := List.getElem_mem _
  simp only [route,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h
  · have same := congrArg Fin.val (P.injective (equal.trans h))
    change i.val=0 at same
    omega
  · exact old i (by omega) (equal.trans h)
  · exact a.property i (equal.trans h)
  · exact z.property i (equal.trans h)
  · exact y.property i (equal.trans h)
  have same := congrArg Fin.val (P.injective (equal.trans h))
  dsimp [endpoint] at same
  omega

#print axioms from_x
#print axioms to_y
end Erdos556External.C36ShortExceptionalBridge
