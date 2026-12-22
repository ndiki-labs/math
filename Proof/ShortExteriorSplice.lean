module
import all ShortOutsidePacking
import all Erdos556External.PathSegmentSplice

namespace Erdos556External.ShortExteriorSplice
open SimpleGraph Erdos556.OddWindows TwoPathExtension PathExtension
universe u
set_option autoImplicit false

def ExtendsBy {V : Type u} {edge : V→V→Prop} {p : Nat} (P : Path edge (p+1))
    (upper : Nat) : Prop :=
  ∃ d,1≤d ∧ d≤upper ∧ ∃ R : Path edge (p+d+1),
    R.vertex 0=P.vertex 0 ∧ R.vertex (Fin.last (p+d))=P.vertex (Fin.last p)

theorem insert_between {V : Type u} {p upper : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (i j : Fin (p+1)) (ordered : i.val < j.val)
    {x y : Outside P} (W : (GraphPathComponents.outsideGraph G P).Walk x y)
    (positive : j.val < i.val+(W.length+2))
    (short : i.val+(W.length+2)≤j.val+upper) (simple : W.IsPath)
    (first : G.Adj (P.vertex i) x.val)
    (last : G.Adj y.val (P.vertex j)) : ExtendsBy P upper := by
  let r := W.length
  let v (k : Fin (r+2+1)) : V :=
    if k.val=0 then P.vertex i else if k.val=r+2 then P.vertex j
    else (W.getVert (k.val-1)).val
  have fst (k : Fin (r+2+1)) (h : k.val=0) : v k=P.vertex i := ite_eq_left h
  have lst (k : Fin (r+2+1)) (h : k.val=r+2) : v k=P.vertex j := by
    have nonzero : k.val≠0 := by omega
    simp only [v,ite_eq_right nonzero,ite_eq_left h]
  have mid (k : Fin (r+2+1)) (hp : 0<k.val) (hl : k.val<r+2) :
      v k=(W.getVert (k.val-1)).val := by
    simp only [v,ite_eq_right (by omega : k.val≠0),ite_eq_right (by omega : k.val≠r+2)]
  have edge (j : Fin (r+2)) : G.Adj (v j.castSucc) (v j.succ) := by
    have bound := j.isLt
    by_cases start : j.val=0
    · rw [fst _ start,mid _ (by simp) (by change j.val+1<r+2;omega)]
      have next : j.succ.val-1=0 := by change j.val+1-1=0;omega
      rwa [next,Walk.getVert_zero]
    by_cases finish : j.val=r+1
    · rw [mid _ (by change 0<j.val;omega) (by simpa using bound),
        lst _ (by change j.val+1=r+2;omega)]
      have before : j.castSucc.val-1=W.length := by change j.val-1=r;omega
      rwa [before,Walk.getVert_length]
    rw [mid _ (by change 0<j.val;omega) (by simpa using bound),
      mid _ (by simp) (by change j.val+1<r+2;omega)]
    have next : j.succ.val-1=(j.castSucc.val-1)+1 := by change j.val+1-1=(j.val-1)+1;omega
    rw [next]
    exact W.adj_getVert_succ (by change j.val-1<r;omega)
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
      exact ((W.getVert (b.val-1)).property _ eq).elim
    · rw [fst _ bStart] at eq
      by_cases h : a.val=r+2
      · exact (separate (eq.symm.trans (lst a h))).elim
      rw [mid _ (by omega) (by omega)] at eq
      exact ((W.getVert (a.val-1)).property _ eq.symm).elim
    by_cases aLast : a.val=r+2 <;> by_cases bLast : b.val=r+2
    · exact Fin.ext (by omega)
    · rw [lst _ aLast,mid _ (by omega) (by omega)] at eq
      exact ((W.getVert (b.val-1)).property _ eq).elim
    · rw [mid _ (by omega) (by omega),lst _ bLast] at eq
      exact ((W.getVert (a.val-1)).property _ eq.symm).elim
    rw [mid _ (by omega) (by omega),mid _ (by omega) (by omega)] at eq
    have same := simple.getVert_injOn
      (show a.val-1∈Set.Iic W.length by change a.val-1≤r;omega)
      (show b.val-1∈Set.Iic W.length by change b.val-1≤r;omega) (Subtype.ext eq)
    exact Fin.ext (by omega)
  let D : Path G.Adj (r+2+1) := ⟨v,one,edge⟩
  obtain ⟨R,hR,tR,_⟩ := PathSegmentSplice.replace_segment P D (by omega)
    i j ordered (fst ⟨0,by omega⟩ rfl) (lst ⟨r+2,by omega⟩ rfl) (by
      intro t lo hi j
      rw [show D.vertex t=v t from rfl,mid _ lo hi]
      exact (W.getVert (t.val-1)).property j)
  let gain := i.val+(r+2)-j.val
  have changed : p-j.val+i.val+(r+2)=p+gain := by have h := j.isLt; dsimp [gain,r];omega
  have gainPos : 1≤gain := by dsimp [gain,r];omega
  have gainCap : gain≤upper := by dsimp [gain,r];omega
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

theorem insert {V : Type u} {p upper : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (i : Fin p)
    {x y : Outside P} (W : (GraphPathComponents.outsideGraph G P).Walk x y)
    (short : W.length+1≤upper) (simple : W.IsPath)
    (first : G.Adj (P.vertex i.castSucc) x.val)
    (last : G.Adj y.val (P.vertex i.succ)) : ExtendsBy P upper :=
  insert_between G P i.castSucc i.succ (by simp) W (by simp) (by
    change i.val+(W.length+2)≤(i.val+1)+upper
    omega) simple first last

#print axioms insert_between
#print axioms insert
end Erdos556External.ShortExteriorSplice
