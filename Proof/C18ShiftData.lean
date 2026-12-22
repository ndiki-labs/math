module
import all C18ShiftCharge
namespace Erdos556External.C18ShiftData
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension C18ShiftCharge
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
universe u

namespace all5
def rows : Rows 6 5 := fun i=>i
def fee : Fee 6 5 := fun x=>
  match 6*x.1.val+x.2.val with
  | 1 => (1, 2)
  | 2 => (1, 3)
  | 3 => (1, 4)
  | 4 => (1, 5)
  | 5 => (0, 0)
  | 8 => (2, 3)
  | 9 => (2, 4)
  | 10 => (2, 5)
  | 11 => (4, 0)
  | 15 => (3, 4)
  | 16 => (3, 5)
  | 17 => (4, 1)
  | 22 => (4, 5)
  | 23 => (4, 2)
  | 29 => (4, 3)
  | _ => (0,0)
def code (x : Fin 6 × Fin 6) : Nat :=
  match 6*x.1.val+x.2.val with
  | 1 => 88285536
  | 2 => 88281696
  | 3 => 88154976
  | 4 => 85079136
  | 5 => 0
  | 8 => 88286736
  | 9 => 88225296
  | 10 => 86197776
  | 11 => 90252096
  | 15 => 88302096
  | 16 => 87319056
  | 17 => 90321936
  | 22 => 88486416
  | 23 => 90391056
  | 29 => 90452496
  | _ => 0
theorem good : proper rows fee code := by decide +kernel
def allowed (x : Coordinates 6 5) : Bool :=
  decide (x.1.val≠x.2.val ∨ (x.1.val=0 ∧ x.2.val=0))
theorem cost : feasible fee allowed := by decide +kernel
theorem bound : Fintype.card {x : Coordinates 6 5 // allowed x=true}=31 := by
  decide +kernel

theorem pay {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q)
    (unique : ∀ (i j : Fin 6),i<j → ∀ (x y : Exterior P Q apart),
      G.Adj (Q.vertex (rows i)) x.val.val → G.Adj (Q.vertex (rows j)) x.val.val →
      G.Adj (Q.vertex (rows i)) y.val.val → G.Adj (Q.vertex (rows j)) y.val.val → x=y) :
    (∑ i : Fin 6,contacts Q (Q.vertex (rows i)))+
      (∑ i : Fin 6,Fintype.card {z : Exterior P Q apart // G.Adj (Q.vertex (rows i)) z.val.val}) ≤
      Fintype.card (Exterior P Q apart)+31 := by
  have admissible (i : Fin 6) (j : Fin 6) (edge : G.Adj (Q.vertex (rows i)) (Q.vertex j)) :
      allowed (i,j)=true := by
    have different : i.val≠j.val := by
      intro same
      have eq : rows i=j := Fin.ext same
      rw [eq] at edge
      exact G.irrefl edge
    apply decide_eq_true
    exact Or.inl different
  have total := charge G P Q apart detour (by decide) rows fee code allowed good cost admissible unique
  rwa [bound] at total

#print axioms pay
end all5

namespace initial5
def rows : Rows 5 5 := fun i=>i.castSucc
def fee : Fee 5 5 := fun x=>
  match 5*x.1.val+x.2.val with
  | 1 => (1, 2)
  | 2 => (1, 3)
  | 3 => (1, 4)
  | 4 => (1, 5)
  | 7 => (2, 3)
  | 8 => (2, 4)
  | 9 => (2, 5)
  | 13 => (3, 4)
  | 14 => (3, 5)
  | 19 => (4, 5)
  | _ => (0,0)
def code (x : Fin 5 × Fin 5) : Nat :=
  match 5*x.1.val+x.2.val with
  | 1 => 88285536
  | 2 => 88281696
  | 3 => 88154976
  | 4 => 85079136
  | 7 => 88286736
  | 8 => 88225296
  | 9 => 86197776
  | 13 => 88302096
  | 14 => 87319056
  | 19 => 88486416
  | _ => 0
theorem good : proper rows fee code := by decide +kernel
def allowed (x : Coordinates 5 5) : Bool :=
  decide (x.1.val≠x.2.val)
theorem cost : feasible fee allowed := by decide +kernel
theorem bound : Fintype.card {x : Coordinates 5 5 // allowed x=true}=25 := by
  decide +kernel

theorem pay {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q)
    (unique : ∀ (i j : Fin 5),i<j → ∀ (x y : Exterior P Q apart),
      G.Adj (Q.vertex (rows i)) x.val.val → G.Adj (Q.vertex (rows j)) x.val.val →
      G.Adj (Q.vertex (rows i)) y.val.val → G.Adj (Q.vertex (rows j)) y.val.val → x=y) :
    (∑ i : Fin 5,contacts Q (Q.vertex (rows i)))+
      (∑ i : Fin 5,Fintype.card {z : Exterior P Q apart // G.Adj (Q.vertex (rows i)) z.val.val}) ≤
      Fintype.card (Exterior P Q apart)+25 := by
  have admissible (i : Fin 5) (j : Fin 6) (edge : G.Adj (Q.vertex (rows i)) (Q.vertex j)) :
      allowed (i,j)=true := by
    have different : i.val≠j.val := by
      intro same
      have eq : rows i=j := Fin.ext same
      rw [eq] at edge
      exact G.irrefl edge
    apply decide_eq_true
    exact different
  have total := charge G P Q apart detour (by decide) rows fee code allowed good cost admissible unique
  rwa [bound] at total

#print axioms pay
def allowedAbsent (x : Coordinates 5 5) : Bool :=
  decide (x.1.val≠x.2.val ∧ ¬(x.1.val=0 ∧ x.2.val=3) ∧ ¬(x.1.val=3 ∧ x.2.val=0))
theorem costAbsent : feasible fee allowedAbsent := by decide +kernel
theorem boundAbsent : Fintype.card {x : Coordinates 5 5 // allowedAbsent x=true}=23 := by
  decide +kernel

theorem payAbsent {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q)
    (absent : ¬G.Adj (Q.vertex 0) (Q.vertex 3))
    (unique : ∀ (i j : Fin 5),i<j → ∀ (x y : Exterior P Q apart),
      G.Adj (Q.vertex (rows i)) x.val.val → G.Adj (Q.vertex (rows j)) x.val.val →
      G.Adj (Q.vertex (rows i)) y.val.val → G.Adj (Q.vertex (rows j)) y.val.val → x=y) :
    (∑ i : Fin 5,contacts Q (Q.vertex (rows i)))+
      (∑ i : Fin 5,Fintype.card {z : Exterior P Q apart // G.Adj (Q.vertex (rows i)) z.val.val}) ≤
      Fintype.card (Exterior P Q apart)+23 := by
  have admissible (i : Fin 5) (j : Fin 6) (edge : G.Adj (Q.vertex (rows i)) (Q.vertex j)) :
      allowedAbsent (i,j)=true := by
    have different : i.val≠j.val := by
      intro same
      have eq : rows i=j := Fin.ext same
      rw [eq] at edge
      exact G.irrefl edge
    apply decide_eq_true
    refine ⟨different,?_,?_⟩
    · rintro ⟨left,right⟩
      rw [show rows i=0 from Fin.ext left,show j=3 from Fin.ext right] at edge
      exact absent edge
    rintro ⟨left,right⟩
    rw [show rows i=3 from Fin.ext left,show j=0 from Fin.ext right] at edge
    exact absent edge.symm
  have total := charge G P Q apart detour (by decide) rows fee code allowedAbsent good costAbsent admissible unique
  rwa [boundAbsent] at total

#print axioms payAbsent
end initial5

namespace all6
def rows : Rows 7 6 := fun i=>i
def fee : Fee 7 6 := fun x=>
  match 7*x.1.val+x.2.val with
  | 1 => (1, 2)
  | 2 => (1, 3)
  | 3 => (1, 4)
  | 4 => (1, 5)
  | 5 => (1, 6)
  | 6 => (0, 0)
  | 9 => (2, 3)
  | 10 => (2, 4)
  | 11 => (2, 5)
  | 12 => (2, 6)
  | 13 => (5, 0)
  | 17 => (3, 4)
  | 18 => (3, 5)
  | 19 => (3, 6)
  | 20 => (5, 1)
  | 25 => (4, 5)
  | 26 => (4, 6)
  | 27 => (5, 2)
  | 33 => (5, 6)
  | 34 => (5, 3)
  | 41 => (5, 4)
  | _ => (0,0)
def code (x : Fin 7 × Fin 7) : Nat :=
  match 7*x.1.val+x.2.val with
  | 1 => 1698898288
  | 2 => 1698894448
  | 3 => 1698767728
  | 4 => 1695691888
  | 5 => 1629701488
  | 6 => 0
  | 9 => 1698899728
  | 10 => 1698838288
  | 11 => 1696810768
  | 12 => 1647597328
  | 13 => 1729246288
  | 17 => 1698918928
  | 18 => 1697935888
  | 19 => 1665495568
  | 20 => 1730364688
  | 25 => 1699164688
  | 26 => 1683436048
  | 27 => 1731482128
  | 33 => 1702113808
  | 34 => 1732588048
  | 41 => 1733571088
  | _ => 0
theorem good : proper rows fee code := by decide +kernel
def allowed (x : Coordinates 7 6) : Bool :=
  decide (x.1.val≠x.2.val ∨ (x.1.val=0 ∧ x.2.val=0))
theorem cost : feasible fee allowed := by decide +kernel
theorem bound : Fintype.card {x : Coordinates 7 6 // allowed x=true}=43 := by
  decide +kernel

theorem pay {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q)
    (unique : ∀ (i j : Fin 7),i<j → ∀ (x y : Exterior P Q apart),
      G.Adj (Q.vertex (rows i)) x.val.val → G.Adj (Q.vertex (rows j)) x.val.val →
      G.Adj (Q.vertex (rows i)) y.val.val → G.Adj (Q.vertex (rows j)) y.val.val → x=y) :
    (∑ i : Fin 7,contacts Q (Q.vertex (rows i)))+
      (∑ i : Fin 7,Fintype.card {z : Exterior P Q apart // G.Adj (Q.vertex (rows i)) z.val.val}) ≤
      Fintype.card (Exterior P Q apart)+43 := by
  have admissible (i : Fin 7) (j : Fin 7) (edge : G.Adj (Q.vertex (rows i)) (Q.vertex j)) :
      allowed (i,j)=true := by
    have different : i.val≠j.val := by
      intro same
      have eq : rows i=j := Fin.ext same
      rw [eq] at edge
      exact G.irrefl edge
    apply decide_eq_true
    exact Or.inl different
  have total := charge G P Q apart detour (by decide) rows fee code allowed good cost admissible unique
  rwa [bound] at total

#print axioms pay
end all6

namespace initial6
def rows : Rows 6 6 := fun i=>i.castSucc
def fee : Fee 6 6 := fun x=>
  match 6*x.1.val+x.2.val with
  | 1 => (1, 2)
  | 2 => (1, 3)
  | 3 => (1, 4)
  | 4 => (1, 5)
  | 5 => (1, 6)
  | 8 => (2, 3)
  | 9 => (2, 4)
  | 10 => (2, 5)
  | 11 => (2, 6)
  | 15 => (3, 4)
  | 16 => (3, 5)
  | 17 => (3, 6)
  | 22 => (4, 5)
  | 23 => (4, 6)
  | 29 => (5, 6)
  | _ => (0,0)
def code (x : Fin 6 × Fin 6) : Nat :=
  match 6*x.1.val+x.2.val with
  | 1 => 1698898288
  | 2 => 1698894448
  | 3 => 1698767728
  | 4 => 1695691888
  | 5 => 1629701488
  | 8 => 1698899728
  | 9 => 1698838288
  | 10 => 1696810768
  | 11 => 1647597328
  | 15 => 1698918928
  | 16 => 1697935888
  | 17 => 1665495568
  | 22 => 1699164688
  | 23 => 1683436048
  | 29 => 1702113808
  | _ => 0
theorem good : proper rows fee code := by decide +kernel
def allowed (x : Coordinates 6 6) : Bool :=
  decide (x.1.val≠x.2.val)
theorem cost : feasible fee allowed := by decide +kernel
theorem bound : Fintype.card {x : Coordinates 6 6 // allowed x=true}=36 := by
  decide +kernel

theorem pay {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q)
    (unique : ∀ (i j : Fin 6),i<j → ∀ (x y : Exterior P Q apart),
      G.Adj (Q.vertex (rows i)) x.val.val → G.Adj (Q.vertex (rows j)) x.val.val →
      G.Adj (Q.vertex (rows i)) y.val.val → G.Adj (Q.vertex (rows j)) y.val.val → x=y) :
    (∑ i : Fin 6,contacts Q (Q.vertex (rows i)))+
      (∑ i : Fin 6,Fintype.card {z : Exterior P Q apart // G.Adj (Q.vertex (rows i)) z.val.val}) ≤
      Fintype.card (Exterior P Q apart)+36 := by
  have admissible (i : Fin 6) (j : Fin 7) (edge : G.Adj (Q.vertex (rows i)) (Q.vertex j)) :
      allowed (i,j)=true := by
    have different : i.val≠j.val := by
      intro same
      have eq : rows i=j := Fin.ext same
      rw [eq] at edge
      exact G.irrefl edge
    apply decide_eq_true
    exact different
  have total := charge G P Q apart detour (by decide) rows fee code allowed good cost admissible unique
  rwa [bound] at total

#print axioms pay
end initial6

end Erdos556External.C18ShiftData
