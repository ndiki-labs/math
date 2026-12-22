module
import all C24ShortSegment
import all C24ShortWindowBridge

namespace Erdos556External.C24StockLocal
open SimpleGraph Erdos556.OddWindows TwoPathExtension PathExtension
open ShortExteriorSplice (ExtendsBy)
open scoped Classical
set_option autoImplicit false
universe u

abbrev pt {V : Type u} {p : Nat} {edge : V→V→Prop} (P : Path edge (p+1))
    (i : Nat) (bound : i ≤ p) : V := P.vertex ⟨i,by omega⟩

private theorem distinct_points {V : Type u} {p : Nat} {edge : V→V→Prop}
    (P : Path edge (p+1)) {a b : Nat} (ha : a ≤ p) (hb : b ≤ p) (different : a≠b) :
    pt P a ha≠pt P b hb :=
  fun eq=>different (congrArg Fin.val (P.injective eq))

theorem both_fans {V : Type u} {p i : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (roof : i+3 ≤ p) (x y : Outside P)
    (x0 : G.Adj (pt P i (by omega)) x.val) (x2 : G.Adj x.val (pt P (i+2) (by omega)))
    (y1 : G.Adj (pt P (i+1) (by omega)) y.val) (y3 : G.Adj y.val (pt P (i+3) roof)) :
    ExtendsBy P 8 := by
  classical
  by_cases same : x=y
  · subst y
    obtain ⟨d,lo,hi,Q,first,last⟩ := CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
      P x.val x.property ⟨i,by omega⟩ ⟨i+1,by omega⟩ rfl x0.symm y1.symm
    exact ⟨d,lo,by omega,Q,first,last⟩
  have diff : x.val≠y.val := fun eq=>same (Subtype.ext eq)
  let a := pt P i (by omega)
  let b := pt P (i+1) (by omega)
  let c := pt P (i+2) (by omega)
  let d := pt P (i+3) roof
  have path : Erdos556Splices.Simple G.Adj [a,x.val,c,b,y.val,d] := by
    refine ⟨?_,.cons x0 (.cons x2 (.cons (P.step ⟨i+1,by omega⟩).symm
      (.cons y1 (.cons y3 (.single _)))))⟩
    have ac : a≠c := distinct_points P (by omega) (by omega) (by omega)
    have ab : a≠b := distinct_points P (by omega) (by omega) (by omega)
    have ad : a≠d := distinct_points P (by omega) (by omega) (by omega)
    have cb : c≠b := distinct_points P (by omega) (by omega) (by omega)
    have cd : c≠d := distinct_points P (by omega) (by omega) (by omega)
    have bd : b≠d := distinct_points P (by omega) (by omega) (by omega)
    simp [List.nodup_cons,ac,ab,ad,cb,cd,bd,diff,
      x.property,y.property,fun k=>(x.property k).symm,fun k=>(y.property k).symm,
      a,b,c,d,pt,P.injective.eq_iff] <;> omega
  apply C24ShortSegment.extend_of_list P ⟨i,by omega⟩ ⟨i+3,by omega⟩
    [a,x.val,c,b,y.val,d] (s:=5) (by change i < i+3;omega) (by change i+3 < i+5;omega)
    (by change i+5 ≤ i+3+8;omega) path rfl rfl rfl
  intro v mem ha hd k outside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (ha rfl).elim
  · exact x.property k
  · exact distinct_points P (by have h:=k.isLt;omega) (by omega) (by
      change k.val ≤ i ∨ i+3 ≤ k.val at outside
      omega)
  · exact distinct_points P (by have h:=k.isLt;omega) (by omega) (by
      change k.val ≤ i ∨ i+3 ≤ k.val at outside
      omega)
  · exact y.property k
  exact (hd rfl).elim

theorem miss_after_two {V : Type u} {p i : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (roof : i+3 ≤ p) (absent : ¬ExtendsBy P 8) (x : Outside P)
    (first : G.Adj (pt P i (by omega)) x.val)
    (second : G.Adj x.val (pt P (i+2) (by omega))) :
    ¬G.Adj (pt P (i+1) (by omega)) (pt P (i+3) roof) := by
  classical
  intro chord
  let a := pt P i (by omega)
  let b := pt P (i+1) (by omega)
  let c := pt P (i+2) (by omega)
  let d := pt P (i+3) roof
  have route : Erdos556Splices.Simple G.Adj [a,x.val,c,b,d] := by
    refine ⟨?_,.cons first (.cons second (.cons (P.step ⟨i+1,by omega⟩).symm (.cons chord (.single _))))⟩
    have ac : a≠c := distinct_points P (by omega) (by omega) (by omega)
    have ab : a≠b := distinct_points P (by omega) (by omega) (by omega)
    have ad : a≠d := distinct_points P (by omega) (by omega) (by omega)
    have cb : c≠b := distinct_points P (by omega) (by omega) (by omega)
    have cd : c≠d := distinct_points P (by omega) (by omega) (by omega)
    have bd : b≠d := distinct_points P (by omega) (by omega) (by omega)
    simp [List.nodup_cons,ac,ab,ad,cb,cd,bd,x.property,fun k=>(x.property k).symm,a,b,c,d,pt,P.injective.eq_iff] <;> omega
  apply absent
  apply C24ShortSegment.extend_of_list P ⟨i,by omega⟩ ⟨i+3,by omega⟩
    [a,x.val,c,b,d] (s:=4) (by change i < i+3;omega) (by change i+3 < i+4;omega)
    (by change i+4 ≤ i+3+8;omega) route rfl rfl rfl
  intro v mem ha hd k outside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (ha rfl).elim
  · exact x.property k
  · exact distinct_points P (by have h:=k.isLt;omega) (by omega) (by
      change k.val ≤ i ∨ i+3 ≤ k.val at outside
      omega)
  · exact distinct_points P (by have h:=k.isLt;omega) (by omega) (by
      change k.val ≤ i ∨ i+3 ≤ k.val at outside
      omega)
  exact (hd rfl).elim

theorem miss_before_two {V : Type u} {p i : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (roof : i+3 ≤ p) (absent : ¬ExtendsBy P 8) (x : Outside P)
    (first : G.Adj (pt P (i+1) (by omega)) x.val)
    (second : G.Adj x.val (pt P (i+3) (by omega))) :
    ¬G.Adj (pt P (i+0) (by omega)) (pt P (i+2) (by omega)) := by
  classical
  intro chord
  let a := pt P (i+0) (by omega)
  let b := pt P (i+1) (by omega)
  let c := pt P (i+2) (by omega)
  let d := pt P (i+3) (by omega)
  have route : Erdos556Splices.Simple G.Adj [a,c,b,x.val,d] := by
    refine ⟨?_,.cons chord (.cons (P.step ⟨i+1,by omega⟩).symm (.cons first (.cons second (.single _))))⟩
    have dac : a≠c := distinct_points P (by omega) (by omega) (by omega)
    have dab : a≠b := distinct_points P (by omega) (by omega) (by omega)
    have dad : a≠d := distinct_points P (by omega) (by omega) (by omega)
    have dcb : c≠b := distinct_points P (by omega) (by omega) (by omega)
    have dcd : c≠d := distinct_points P (by omega) (by omega) (by omega)
    have dbd : b≠d := distinct_points P (by omega) (by omega) (by omega)
    simp [List.nodup_cons,dac,dab,dad,dcb,dcd,dbd,x.property,fun k=>(x.property k).symm,a,b,c,d,pt,P.injective.eq_iff] <;> omega
  apply absent
  apply C24ShortSegment.extend_of_list P ⟨i,by omega⟩ ⟨i+3,by omega⟩
    [a,c,b,x.val,d] (s:=4) (by change i < i+3;omega) (by change i+3 < i+4;omega)
    (by change i+4 ≤ i+3+8;omega) route rfl rfl rfl
  intro v mem ha hz k outside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (ha rfl).elim
  · exact distinct_points P (by have h:=k.isLt;omega) (by omega) (by
      change k.val ≤ i ∨ i+3 ≤ k.val at outside
      omega)
  · exact distinct_points P (by have h:=k.isLt;omega) (by omega) (by
      change k.val ≤ i ∨ i+3 ≤ k.val at outside
      omega)
  · exact x.property k
  · exact (hz rfl).elim

theorem miss_after_three {V : Type u} {p i : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (roof : i+4 ≤ p) (absent : ¬ExtendsBy P 8) (x : Outside P)
    (first : G.Adj (pt P (i+0) (by omega)) x.val)
    (second : G.Adj x.val (pt P (i+3) (by omega))) :
    ¬G.Adj (pt P (i+1) (by omega)) (pt P (i+4) (by omega)) := by
  classical
  intro chord
  let a := pt P (i+0) (by omega)
  let b := pt P (i+1) (by omega)
  let c := pt P (i+2) (by omega)
  let d := pt P (i+3) (by omega)
  let e := pt P (i+4) (by omega)
  have route : Erdos556Splices.Simple G.Adj [a,x.val,d,c,b,e] := by
    refine ⟨?_,.cons first (.cons second (.cons (P.step ⟨i+2,by omega⟩).symm (.cons (P.step ⟨i+1,by omega⟩).symm (.cons chord (.single _)))))⟩
    have dad : a≠d := distinct_points P (by omega) (by omega) (by omega)
    have dac : a≠c := distinct_points P (by omega) (by omega) (by omega)
    have dab : a≠b := distinct_points P (by omega) (by omega) (by omega)
    have dae : a≠e := distinct_points P (by omega) (by omega) (by omega)
    have ddc : d≠c := distinct_points P (by omega) (by omega) (by omega)
    have ddb : d≠b := distinct_points P (by omega) (by omega) (by omega)
    have dde : d≠e := distinct_points P (by omega) (by omega) (by omega)
    have dcb : c≠b := distinct_points P (by omega) (by omega) (by omega)
    have dce : c≠e := distinct_points P (by omega) (by omega) (by omega)
    have dbe : b≠e := distinct_points P (by omega) (by omega) (by omega)
    simp [List.nodup_cons,dad,dac,dab,dae,ddc,ddb,dde,dcb,dce,dbe,x.property,fun k=>(x.property k).symm,a,b,c,d,e,pt,P.injective.eq_iff] <;> omega
  apply absent
  apply C24ShortSegment.extend_of_list P ⟨i,by omega⟩ ⟨i+4,by omega⟩
    [a,x.val,d,c,b,e] (s:=5) (by change i < i+4;omega) (by change i+4 < i+5;omega)
    (by change i+5 ≤ i+4+8;omega) route rfl rfl rfl
  intro v mem ha hz k outside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (ha rfl).elim
  · exact x.property k
  · exact distinct_points P (by have h:=k.isLt;omega) (by omega) (by
      change k.val ≤ i ∨ i+4 ≤ k.val at outside
      omega)
  · exact distinct_points P (by have h:=k.isLt;omega) (by omega) (by
      change k.val ≤ i ∨ i+4 ≤ k.val at outside
      omega)
  · exact distinct_points P (by have h:=k.isLt;omega) (by omega) (by
      change k.val ≤ i ∨ i+4 ≤ k.val at outside
      omega)
  · exact (hz rfl).elim

theorem miss_before_three {V : Type u} {p i : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (roof : i+4 ≤ p) (absent : ¬ExtendsBy P 8) (x : Outside P)
    (first : G.Adj (pt P (i+1) (by omega)) x.val)
    (second : G.Adj x.val (pt P (i+4) (by omega))) :
    ¬G.Adj (pt P (i+0) (by omega)) (pt P (i+3) (by omega)) := by
  classical
  intro chord
  let a := pt P (i+0) (by omega)
  let b := pt P (i+1) (by omega)
  let c := pt P (i+2) (by omega)
  let d := pt P (i+3) (by omega)
  let e := pt P (i+4) (by omega)
  have route : Erdos556Splices.Simple G.Adj [a,d,c,b,x.val,e] := by
    refine ⟨?_,.cons chord (.cons (P.step ⟨i+2,by omega⟩).symm (.cons (P.step ⟨i+1,by omega⟩).symm (.cons first (.cons second (.single _)))))⟩
    have dad : a≠d := distinct_points P (by omega) (by omega) (by omega)
    have dac : a≠c := distinct_points P (by omega) (by omega) (by omega)
    have dab : a≠b := distinct_points P (by omega) (by omega) (by omega)
    have dae : a≠e := distinct_points P (by omega) (by omega) (by omega)
    have ddc : d≠c := distinct_points P (by omega) (by omega) (by omega)
    have ddb : d≠b := distinct_points P (by omega) (by omega) (by omega)
    have dde : d≠e := distinct_points P (by omega) (by omega) (by omega)
    have dcb : c≠b := distinct_points P (by omega) (by omega) (by omega)
    have dce : c≠e := distinct_points P (by omega) (by omega) (by omega)
    have dbe : b≠e := distinct_points P (by omega) (by omega) (by omega)
    simp [List.nodup_cons,dad,dac,dab,dae,ddc,ddb,dde,dcb,dce,dbe,x.property,fun k=>(x.property k).symm,a,b,c,d,e,pt,P.injective.eq_iff] <;> omega
  apply absent
  apply C24ShortSegment.extend_of_list P ⟨i,by omega⟩ ⟨i+4,by omega⟩
    [a,d,c,b,x.val,e] (s:=5) (by change i < i+4;omega) (by change i+4 < i+5;omega)
    (by change i+5 ≤ i+4+8;omega) route rfl rfl rfl
  intro v mem ha hz k outside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (ha rfl).elim
  · exact distinct_points P (by have h:=k.isLt;omega) (by omega) (by
      change k.val ≤ i ∨ i+4 ≤ k.val at outside
      omega)
  · exact distinct_points P (by have h:=k.isLt;omega) (by omega) (by
      change k.val ≤ i ∨ i+4 ≤ k.val at outside
      omega)
  · exact distinct_points P (by have h:=k.isLt;omega) (by omega) (by
      change k.val ≤ i ∨ i+4 ≤ k.val at outside
      omega)
  · exact x.property k
  · exact (hz rfl).elim

#print axioms both_fans
#print axioms miss_after_two
#print axioms miss_before_two
#print axioms miss_after_three
#print axioms miss_before_three
end Erdos556External.C24StockLocal
