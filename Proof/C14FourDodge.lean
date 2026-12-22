module
import all C16Rows

namespace Erdos556External.C14FourDodge
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open C28LongChordRoute (digit)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
universe u

abbrev Link (n : Nat) := Fin n→Fin n→Bool

def visit {n : Nat} (code i : Nat) : Fin (n+1) :=
  ⟨digit code i%(n+1),Nat.mod_lt _ (by omega)⟩

def okay {n : Nat} (known : Link n) (a b : Fin n) (i j : Fin (n+1)) : Prop :=
  if x : i.val<n then
    if y : j.val<n then known ⟨i.val,x⟩ ⟨j.val,y⟩=true
    else i.val=a.val ∨ i.val=b.val
  else j.val<n ∧ (j.val=a.val ∨ j.val=b.val)

instance {n : Nat} (known : Link n) (a b : Fin n) (i j : Fin (n+1)) :
    Decidable (okay known a b i j) := by
  unfold okay
  split <;> try split
  all_goals infer_instance

def Valid {n : Nat} (known : Link n) (a b : Fin n) (code : Nat) : Prop :=
  let d := code%4
  let route := visit (n:=n) (code/4)
  1≤d ∧ d≤2 ∧ (route 0).val=0 ∧ (route (4+d)).val=4 ∧
  Function.Injective (fun i : Fin (4+d+1)=>route i.val) ∧
  ∀ i : Fin (4+d),okay known a b (route i.val) (route (i.val+1))

instance {n : Nat} (known : Link n) (a b : Fin n) (code : Nat) :
    Decidable (Valid known a b code) := by
  unfold Valid Function.Injective
  infer_instance

theorem forbid {V : Type u} {p n : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬OutsideExtension P Q) (lower : 5≤n)
    (v : Fin n→V) (once : Function.Injective v)
    (base : ∀ (i : Fin n) (j : Fin 5),i.val=j.val→v i=Q.vertex j)
    (out : ∀ i j,P.vertex i≠v j)
    (known : Link n) (sound : ∀ i j,known i j=true→G.Adj (v i) (v j))
    (a b : Fin n) (code : Nat) (cert : Valid known a b code)
    (x : Exterior P Q apart) (fresh : ∀ i,v i≠x.val.val)
    (ax : G.Adj (v a) x.val.val) (bx : G.Adj (v b) x.val.val) : False := by
  let H (i : Fin (n+1)) := if h:i.val<n then v ⟨i.val,h⟩ else x.val.val
  have injective : Function.Injective H := by
    intro i j eq
    unfold H at eq
    split at eq <;> split at eq
    · exact Fin.ext (congrArg (fun y : Fin n=>y.val) (once eq))
    · exact (fresh _ eq).elim
    · exact (fresh _ eq.symm).elim
    exact Fin.ext (by have:=i.isLt;have:=j.isLt;omega)
  have original (i : Fin (n+1)) (j : Fin 5) (eq : i.val=j.val) : H i=Q.vertex j := by
    unfold H
    rw [dite_eq_left (show i.val<n by have:=j.isLt;omega)]
    exact base _ _ eq
  have next (i j : Fin (n+1)) (ok : okay known a b i j) : G.Adj (H i) (H j) := by
    unfold H
    unfold okay at ok
    split at ok
    · rename_i hi
      rw [dite_eq_left hi]
      split at ok
      · rename_i hj
        rw [dite_eq_left hj]
        exact sound _ _ ok
      rename_i hj
      rw [dite_eq_right hj]
      rcases ok with e|e
      · rw [show (⟨i.val,hi⟩ : Fin n)=a from Fin.ext e]
        exact ax
      rw [show (⟨i.val,hi⟩ : Fin n)=b from Fin.ext e]
      exact bx
    rename_i hi
    rw [dite_eq_right hi,dite_eq_left ok.1]
    rcases ok.2 with e|e
    · rw [show (⟨j.val,ok.1⟩ : Fin n)=a from Fin.ext e]
      exact ax.symm
    rw [show (⟨j.val,ok.1⟩ : Fin n)=b from Fin.ext e]
    exact bx.symm
  let d := code%4
  let atRank := visit (n:=n) (code/4)
  obtain ⟨lo,hi,l,r,inj,steps⟩ := cert
  let T : Path G.Adj (4+d+1) :=
    ⟨fun i=>H (atRank i.val),injective.comp inj,fun i=>next _ _ (steps i)⟩
  apply absent
  refine ⟨d,lo,hi,T,original _ _ l,original _ _ r,?_⟩
  intro i j
  change P.vertex i≠H (atRank j.val)
  unfold H
  split
  · exact out _ _
  exact x.val.property i

#print axioms forbid


private def frame (a b i j : Fin 5) : Bool := decide
  (i.val+1=j.val ∨ j.val+1=i.val ∨ (i=a ∧ j=b) ∨ (i=b ∧ j=a))

theorem chord {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬OutsideExtension P Q)
    (i j a b : Fin 5) (code : Nat) (cert : Valid (frame a b) i j code)
    (x : Exterior P Q apart)
    (ix : G.Adj (Q.vertex i) x.val.val) (jx : G.Adj (Q.vertex j) x.val.val) :
    ¬G.Adj (Q.vertex a) (Q.vertex b) := by
  intro edge
  have sound (r s : Fin 5) (hit : frame a b r s=true) : G.Adj (Q.vertex r) (Q.vertex s) := by
    rcases of_decide_eq_true hit with near|near|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C16Rows.forward Q r s near
    · exact (C16Rows.forward Q s r near).symm
    · exact edge
    exact edge.symm
  exact forbid G P Q apart absent (by decide) Q.vertex Q.injective
    (fun _ _ eq=>congrArg _ (Fin.ext eq)) apart _ sound i j code cert x
    (C16Rows.distinct x) ix jx

theorem no0101 {V : Type u} {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (absent : ¬OutsideExtension P Q) (x : Exterior P Q apart)
    (ix : G.Adj (Q.vertex 0) x.val.val) (jx : G.Adj (Q.vertex 1) x.val.val) : False :=
  chord G P Q apart absent 0 1 0 1 17597761 (by decide +kernel) x ix jx (Q.step 0)

theorem no1201 {V : Type u} {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (absent : ¬OutsideExtension P Q) (x : Exterior P Q apart)
    (ix : G.Adj (Q.vertex 1) x.val.val) (jx : G.Adj (Q.vertex 2) x.val.val) : False :=
  chord G P Q apart absent 1 2 0 1 17601601 (by decide +kernel) x ix jx (Q.step 0)

theorem no2301 {V : Type u} {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (absent : ¬OutsideExtension P Q) (x : Exterior P Q apart)
    (ix : G.Adj (Q.vertex 2) x.val.val) (jx : G.Adj (Q.vertex 3) x.val.val) : False :=
  chord G P Q apart absent 2 3 0 1 17647681 (by decide +kernel) x ix jx (Q.step 0)

theorem no3401 {V : Type u} {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (absent : ¬OutsideExtension P Q) (x : Exterior P Q apart)
    (ix : G.Adj (Q.vertex 3) x.val.val) (jx : G.Adj (Q.vertex 4) x.val.val) : False :=
  chord G P Q apart absent 3 4 0 1 18139201 (by decide +kernel) x ix jx (Q.step 0)

theorem no0213 {V : Type u} {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (absent : ¬OutsideExtension P Q) (x : Exterior P Q apart)
    (ix : G.Adj (Q.vertex 0) x.val.val) (jx : G.Adj (Q.vertex 2) x.val.val) : ¬G.Adj (Q.vertex 1) (Q.vertex 3) :=
  chord G P Q apart absent 0 2 1 3 17582401 (by decide +kernel) x ix jx

theorem no2413 {V : Type u} {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (absent : ¬OutsideExtension P Q) (x : Exterior P Q apart)
    (ix : G.Adj (Q.vertex 2) x.val.val) (jx : G.Adj (Q.vertex 4) x.val.val) : ¬G.Adj (Q.vertex 1) (Q.vertex 3) :=
  chord G P Q apart absent 2 4 1 3 18123841 (by decide +kernel) x ix jx

theorem no0314 {V : Type u} {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (absent : ¬OutsideExtension P Q) (x : Exterior P Q apart)
    (ix : G.Adj (Q.vertex 0) x.val.val) (jx : G.Adj (Q.vertex 3) x.val.val) : ¬G.Adj (Q.vertex 1) (Q.vertex 4) :=
  chord G P Q apart absent 0 3 1 4 17075521 (by decide +kernel) x ix jx

theorem no1403 {V : Type u} {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (absent : ¬OutsideExtension P Q) (x : Exterior P Q apart)
    (ix : G.Adj (Q.vertex 1) x.val.val) (jx : G.Adj (Q.vertex 4) x.val.val) : ¬G.Adj (Q.vertex 0) (Q.vertex 3) :=
  chord G P Q apart absent 1 4 0 3 18106561 (by decide +kernel) x ix jx

theorem no1302 {V : Type u} {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (absent : ¬OutsideExtension P Q) (x : Exterior P Q apart)
    (ix : G.Adj (Q.vertex 1) x.val.val) (jx : G.Adj (Q.vertex 3) x.val.val) : ¬G.Adj (Q.vertex 0) (Q.vertex 2) :=
  chord G P Q apart absent 1 3 0 2 17646721 (by decide +kernel) x ix jx

theorem no1324 {V : Type u} {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (absent : ¬OutsideExtension P Q) (x : Exterior P Q apart)
    (ix : G.Adj (Q.vertex 1) x.val.val) (jx : G.Adj (Q.vertex 3) x.val.val) : ¬G.Adj (Q.vertex 2) (Q.vertex 4) :=
  chord G P Q apart absent 1 3 2 4 17355841 (by decide +kernel) x ix jx

private def fork (i j : Fin 6) : Bool := decide (
  (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨
  (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨
  (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) ∨
  (i=2 ∧ j=5) ∨ (i=5 ∧ j=2) ∨
  (i=3 ∧ j=4) ∨ (i=4 ∧ j=3))

theorem separate {V : Type u} {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (absent : ¬OutsideExtension P Q) (y : Exterior P Q apart)
    (mid : G.Adj (Q.vertex 2) y.val.val) (i : Fin 5) (notMid : i≠2)
    (x : Exterior P Q apart) (ix : G.Adj (Q.vertex i) x.val.val)
    (yx : G.Adj y.val.val x.val.val) : False := by
  let v := C16Rows.vertex y
  have base (a : Fin 6) (b : Fin 5) (eq : a.val=b.val) : v a=Q.vertex b := by
    rw [show a=b.castSucc from Fin.ext eq]
    exact C16Rows.base y b
  have sound (a b : Fin 6) (hit : fork a b=true) : G.Adj (v a) (v b) := by
    rcases of_decide_eq_true hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (Q.step 0)
    · exact (Q.step 0).symm
    · exact (Q.step 1)
    · exact (Q.step 1).symm
    · exact (Q.step 2)
    · exact (Q.step 2).symm
    · exact mid
    · exact mid.symm
    · exact (Q.step 3)
    · exact (Q.step 3).symm
  have fresh (a : Fin 6) : v a≠x.val.val := by
    intro same
    by_cases short : a.val<5
    · rw [base _ ⟨a.val,short⟩ rfl] at same
      exact C16Rows.distinct x _ same
    rw [show a=5 from Fin.ext (show a.val=5 by have:=a.isLt;omega)] at same
    change y.val.val=x.val.val at same
    rw [same] at yx
    exact G.irrefl yx
  have code : ∃ c,Valid fork i.castSucc 5 c := by
    fin_cases i
    · exact ⟨17601921,by decide +kernel⟩
    · exact ⟨281630786,by decide +kernel⟩
    · exact (notMid rfl).elim
    · exact ⟨282675266,by decide +kernel⟩
    · exact ⟨18434113,by decide +kernel⟩
  obtain ⟨c,cert⟩ := code
  exact forbid G P Q apart absent (by decide) v (C16Rows.once y) base (C16Rows.outside y)
    _ sound i.castSucc 5 c cert x fresh (by rw [base _ i rfl];exact ix) yx

#print axioms separate
end Erdos556External.C14FourDodge
