module
import all ShortBicycleGrowth
import all C18CycleBlock
namespace Erdos556External.C16FanGrowth
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
universe u
set_option autoImplicit false
set_option maxHeartbeats 1200000

private def cappedVertex {V:Type u} {edge:V → V → Prop} {p r:Nat}
    (P:Path edge (p+1)) (Q:Path edge (r+1)) (i j:Fin (p+1)) (t:Fin (r+3)):V:=
  if first:t.val=0 then P.vertex i
  else if middle:t.val < r+2 then Q.vertex ⟨t.val-1,by omega⟩
  else P.vertex j

private def cappedPath {V:Type u} {edge:V → V → Prop} {p r:Nat}
    (P:Path edge (p+1)) (Q:Path edge (r+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (i j:Fin (p+1)) (ordered:i.val < j.val)
    (enter:edge (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave:edge (Q.vertex ⟨r,by omega⟩) (P.vertex j)):Path edge (r+3) where
  vertex:=cappedVertex P Q i j
  injective:=by
    intro a b same
    have aa:=a.isLt
    have bb:=b.isLt
    unfold cappedVertex at same
    by_cases a0:a.val=0 <;> by_cases b0:b.val=0
    · exact Fin.ext (by omega)
    · simp only [dite_eq_left a0,dite_eq_right b0] at same
      by_cases bm:b.val < r+2
      · simp only [dite_eq_left bm] at same
        exact False.elim (apart _ _ same)
      · simp only [dite_eq_right bm] at same
        have indices:=congrArg Fin.val (P.injective same)
        omega
    · simp only [dite_eq_right a0,dite_eq_left b0] at same
      by_cases am:a.val < r+2
      · simp only [dite_eq_left am] at same
        exact False.elim (apart _ _ same.symm)
      · simp only [dite_eq_right am] at same
        have indices:=congrArg Fin.val (P.injective same)
        omega
    · simp only [dite_eq_right a0,dite_eq_right b0] at same
      by_cases am:a.val < r+2 <;> by_cases bm:b.val < r+2
      · simp only [dite_eq_left am,dite_eq_left bm] at same
        have values:=congrArg Fin.val (Q.injective same)
        change a.val-1=b.val-1 at values
        exact Fin.ext (by omega)
      · simp only [dite_eq_left am,dite_eq_right bm] at same
        exact False.elim (apart _ _ same.symm)
      · simp only [dite_eq_right am,dite_eq_left bm] at same
        exact False.elim (apart _ _ same)
      · exact Fin.ext (by omega)
  step:=by
    intro t
    have ht:=t.isLt
    by_cases first:t.val=0
    · have next:¬t.val+1=0:=by omega
      have middle:t.val+1 < r+2:=by omega
      have index:t.val+1-1=0:=by omega
      simpa only [cappedVertex,dite_eq_left first,dite_eq_right next,dite_eq_left middle,index] using enter
    · by_cases inside:t.val < r+1
      · have here:t.val < r+2:=by omega
        have next:¬t.val+1=0:=by omega
        have middle:t.val+1 < r+2:=by omega
        have index:t.val+1-1=(t.val-1)+1:=by omega
        simpa only [cappedVertex,dite_eq_right first,dite_eq_left here,dite_eq_right next,dite_eq_left middle,index] using Q.step ⟨t.val-1,by omega⟩
      · have here:t.val < r+2:=by omega
        have next:¬t.val+1=0:=by omega
        have middle:¬t.val+1 < r+2:=by omega
        have index:t.val-1=r:=by omega
        simpa only [cappedVertex,dite_eq_right first,dite_eq_left here,dite_eq_right next,dite_eq_right middle,index] using leave


theorem bridge {V:Type u} {edge:V → V → Prop} {p r upper:Nat}
    (P:Path edge (p+1)) (Q:Path edge (r+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (i j:Fin (p+1)) (ordered:i.val < j.val) (lower:i.val+r+2 ≤ j.val+upper) (longer:j.val ≤ i.val+r+1)
    (enter:edge (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave:edge (Q.vertex ⟨r,by omega⟩) (P.vertex j)):ExtendsBy P upper := by
  let D:=cappedPath P Q apart i j ordered enter leave
  have first:D.vertex ⟨0,by omega⟩=P.vertex i:=by simp [D,cappedPath,cappedVertex]
  have last:D.vertex ⟨r+2,by omega⟩=P.vertex j:=by simp [D,cappedPath,cappedVertex]
  obtain ⟨R,hR,tR,_⟩ := PathSegmentSplice.replace_segment P D (by omega) i j ordered first last (by
    intro t positive below k
    change P.vertex k≠cappedVertex P Q i j t
    simpa only [cappedVertex,dite_eq_right (show ¬t.val=0 by omega),dite_eq_left below] using
      apart k ⟨t.val-1,by omega⟩)
  let gain := i.val+(r+2)-j.val
  have changed : p-j.val+i.val+(r+2)=p+gain := by have h := j.isLt; dsimp [gain];omega
  have gainPos : 1≤gain := by dsimp [gain];omega
  have gainCap : gain≤upper := by dsimp [gain];omega
  let S : Path edge (p+gain+1) :=
    ⟨fun k=>R.vertex ⟨k.val,by have h := k.isLt;omega⟩,
      fun a b same=>Fin.ext (congrArg
        (fun w : Fin (p-j.val+i.val+(r+2)+1)=>w.val) (R.injective same)),
      fun k=>R.step ⟨k.val,by have h := k.isLt;omega⟩⟩
  refine ⟨gain,gainPos,gainCap,S,hR,?_⟩
  change R.vertex ⟨p+gain,by omega⟩=P.vertex (Fin.last p)
  have endEq : (⟨p+gain,by omega⟩ : Fin (p-j.val+i.val+(r+2)+1)) =
      ⟨p-j.val+i.val+(r+2),by omega⟩ := Fin.ext (by exact changed.symm)
  exact (congrArg R.vertex endEq).trans tR


#print axioms bridge
end Erdos556External.C16FanGrowth
