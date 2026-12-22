module
import all ShortExteriorSplice

namespace Erdos556External.C16Splice
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
universe u
set_option autoImplicit false

theorem insert {V : Type u} {p r upper : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (r+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (i j : Fin (p+1)) (ordered : i.val < j.val)
    (positive : j.val < i.val+(r+2)) (short : i.val+(r+2)≤j.val+upper)
    (first : G.Adj (P.vertex i) (Q.vertex 0))
    (last : G.Adj (Q.vertex (Fin.last r)) (P.vertex j)) : ExtendsBy P upper := by
  let w (k : Nat) := Q.vertex ⟨min k r,by omega⟩
  have w0 : w 0=Q.vertex 0 := congrArg Q.vertex (Fin.ext (by simp))
  have wR : w r=Q.vertex (Fin.last r) := congrArg Q.vertex (Fin.ext (by simp))
  have away (k : Nat) (a : Fin (p+1)) : P.vertex a≠w k := apart a _
  have injective (a b : Nat) (a₀ : a≤r) (b₀ : b≤r) (same : w a=w b) : a=b := by
    have eq : min a r=min b r := congrArg Fin.val (Q.injective same)
    omega
  have step {k : Nat} (h : k<r) : G.Adj (w k) (w (k+1)) := by
    let a : Fin r := ⟨k,h⟩
    have edge : G.Adj (Q.vertex a.castSucc) (Q.vertex a.succ) := Q.step a
    have left : w k=Q.vertex a.castSucc := congrArg Q.vertex (Fin.ext (min_eq_left (by omega : k≤r)))
    have right : w (k+1)=Q.vertex a.succ := congrArg Q.vertex (Fin.ext (min_eq_left (by omega : k+1≤r)))
    rwa [left,right]
  let v (k : Fin (r+2+1)) : V :=
    if k.val=0 then P.vertex i else if k.val=r+2 then P.vertex j
    else w (k.val-1)
  have fst (k : Fin (r+2+1)) (h : k.val=0) : v k=P.vertex i := ite_eq_left h
  have lst (k : Fin (r+2+1)) (h : k.val=r+2) : v k=P.vertex j := by
    have nonzero : k.val≠0 := by omega
    simp only [v,ite_eq_right nonzero,ite_eq_left h]
  have mid (k : Fin (r+2+1)) (hp : 0<k.val) (hl : k.val<r+2) :
      v k=w (k.val-1) := by
    simp only [v,ite_eq_right (by omega : k.val≠0),ite_eq_right (by omega : k.val≠r+2)]
  have edge (j : Fin (r+2)) : G.Adj (v j.castSucc) (v j.succ) := by
    have bound := j.isLt
    by_cases start : j.val=0
    · rw [fst _ start,mid _ (by simp) (by change j.val+1<r+2;omega)]
      have next : j.succ.val-1=0 := by change j.val+1-1=0;omega
      rwa [next,w0]
    by_cases finish : j.val=r+1
    · rw [mid _ (by change 0<j.val;omega) (by simpa using bound),
        lst _ (by change j.val+1=r+2;omega)]
      have before : j.castSucc.val-1 = r := by change j.val-1=r;omega
      rwa [before,wR]
    rw [mid _ (by change 0<j.val;omega) (by simpa using bound),
      mid _ (by simp) (by change j.val+1<r+2;omega)]
    have next : j.succ.val-1=(j.castSucc.val-1)+1 := by change j.val+1-1=(j.val-1)+1;omega
    rw [next]
    exact step (by change j.val-1<r;omega)
  have separate : P.vertex i≠P.vertex j := by
    intro eq
    have same := congrArg Fin.val (P.injective eq)
    exact (Nat.ne_of_lt ordered) same
  have one : Function.Injective v := by
    intro a b eq
    have aRange := a.isLt
    have bRange := b.isLt
    by_cases aStart : a.val=0 <;> by_cases bStart : b.val=0
    · exact Fin.ext (by omega)
    · rw [fst _ aStart] at eq
      by_cases h : b.val=r+2
      · exact (separate (eq.trans (lst b h))).elim
      rw [mid _ (by omega) (by omega)] at eq
      exact (away (b.val-1) _ eq).elim
    · rw [fst _ bStart] at eq
      by_cases h : a.val=r+2
      · exact (separate (eq.symm.trans (lst a h))).elim
      rw [mid _ (by omega) (by omega)] at eq
      exact (away (a.val-1) _ eq.symm).elim
    by_cases aLast : a.val=r+2 <;> by_cases bLast : b.val=r+2
    · exact Fin.ext (by omega)
    · rw [lst _ aLast,mid _ (by omega) (by omega)] at eq
      exact (away (b.val-1) _ eq).elim
    · rw [mid _ (by omega) (by omega),lst _ bLast] at eq
      exact (away (a.val-1) _ eq.symm).elim
    rw [mid _ (by omega) (by omega),mid _ (by omega) (by omega)] at eq
    have same := injective (a.val-1) (b.val-1) (by omega) (by omega) eq
    exact Fin.ext (by omega)
  let D : Path G.Adj (r+2+1) := ⟨v,one,edge⟩
  obtain ⟨R,hR,tR,_⟩ := PathSegmentSplice.replace_segment P D (by omega)
    i j ordered (fst ⟨0,by omega⟩ rfl) (lst ⟨r+2,by omega⟩ rfl) (by
      intro t lo hi j
      rw [show D.vertex t=v t from rfl,mid _ lo hi]
      exact away (t.val-1) j)
  let gain := i.val+(r+2)-j.val
  have changed : p-j.val+i.val+(r+2)=p+gain := by have h := j.isLt; dsimp [gain];omega
  have gainPos : 1≤gain := by dsimp [gain];omega
  have gainCap : gain≤upper := by dsimp [gain];omega
  let S : Path G.Adj (p+gain+1) :=
    ⟨fun k=>R.vertex ⟨k.val,by have h := k.isLt;omega⟩,
      fun a b same=>Fin.ext (congrArg
        (fun w : Fin (p-j.val+i.val+(r+2)+1)=>w.val) (R.injective same)),
      fun k=>R.step ⟨k.val,by have h := k.isLt;omega⟩⟩
  refine ⟨gain,gainPos,gainCap,S,hR,?_⟩
  change R.vertex ⟨p+gain,by omega⟩=P.vertex (Fin.last p)
  have endEq : (⟨p+gain,by omega⟩ : Fin (p-j.val+i.val+(r+2)+1)) =
      ⟨p-j.val+i.val+(r+2),by omega⟩ := Fin.ext (by exact changed.symm)
  exact (congrArg R.vertex endEq).trans tR


#print axioms insert
end Erdos556External.C16Splice
