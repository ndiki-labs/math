module
import all C16Shift
namespace Erdos556External.C14Center
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open C16Shift ThreeSegmentFan
open PathDoubleSweep (contacts)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000
universe u

def row (i : Fin 2) : Fin 6 := ⟨i.val+2,by have:=i.isLt;omega⟩
def cell (i : Fin 2) (j : Fin 6) : Fin 2×Fin 6 :=
  match i.val,j.val with
  | 0,0 => (1,1)
  | 0,4 => (1,5)
  | 0,5 => (0,2)
  | 1,0 => (1,3)
  | 1,1 => (0,0)
  | 1,5 => (0,4)
  | _,_ => (0,0)

def valid (i : Fin 2) (j : Fin 6) : Prop :=
  j.val+1<(row i).val ∨ (row i).val+1<j.val

instance (i : Fin 2) (j : Fin 6) : Decidable (valid i j) := by
  unfold valid
  infer_instance

theorem distinct : ∀ (i k : Fin 2) (j l : Fin 6),valid i j→valid k l→cell i j=cell k l→
    i=k ∧ j=l := by decide +kernel


def route (i : Fin 2) (j : Fin 6) : Nat :=
  match i.val,j.val with
  | 0,0 => 88281696
  | 0,4 => 87319056
  | 1,1 => 88301856
  | 1,5 => 90391056
  | _,_ => 0

theorem mapped : ∀ i j,valid i j→
    let x := row (cell i j).1
    let y := (cell i j).2
    x=y ∨ C28LongChordRoute.Valid (q:=5) 1 (route i j)
      (C18ShiftCharge.present (k:=2) (q:=5) row (cell i j))
      (fun _ : Fin 1=>(row i,j)) := by decide +kernel

def Single {V : Type u} {G : SimpleGraph V} {P : Path G.Adj 12}
    {Q : Path G.Adj 6} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (z : Exterior P Q apart) (a : Fin 6) : Prop :=
  G.Adj (Q.vertex a) z.val.val ∧ ∀ i,G.Adj (Q.vertex i) z.val.val→i=a

theorem find {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 11≤δ)
    (P : Path G.Adj 12) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (missing : ¬Target (G:=G) P Q apart) :
    ∃ y : Exterior P Q apart,Single y 2 ∨ Single y 3 := by
  classical
  let Z := Exterior P Q apart
  let line (i : Fin 2) (z : Z) := G.Adj (Q.vertex (row i)) z.val.val
  let u (i : Fin 2) := contacts P (Q.vertex (row i))
  let v (i : Fin 2) := contacts Q (Q.vertex (row i))
  let d (i : Fin 2) := Fintype.card {z : Z // line i z}
  have one (i : Fin 2) : δ≤u i+v i+d i := by
    let x : Outside P := ⟨Q.vertex (row i),fun j=>apart j (row i)⟩
    have lo := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at lo
    exact lo
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 2))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total
  have onP : (∑ i : Fin 2,u i)≤9 := by
    let T := Q.window (D:=1) ⟨2,by decide⟩
    have pay := CroppedUnorderedGapBudget.selected_injective G P T
      (fun a b=>apart a ⟨2+b.val,by have:=b.isLt;omega⟩) standard id (fun _ _ same=>same)
    have fmt (i : Fin 2) : T.vertex (id i)=Q.vertex (row i) := by
      change Q.vertex ⟨2+i.val,_⟩=Q.vertex (row i)
      exact congrArg Q.vertex (Fin.ext (Nat.add_comm _ _))
    simp only [fmt] at pay
    change (∑ i : Fin 2,u i)+4≤13 at pay
    omega
  by_contra absent
  let D := Σ i : Fin 2,{z : Z // line i z}
  have alternative (x : D) : ∃ j : Fin 6,valid x.1 j ∧ G.Adj (Q.vertex j) x.2.val.val.val := by
    have second : ∃ j : Fin 6,G.Adj (Q.vertex j) x.2.val.val.val ∧ j≠row x.1 := by
      by_contra! lone
      apply absent
      have h : Single x.2.val (row x.1) := ⟨x.2.property,lone⟩
      have cases : row x.1=2 ∨ row x.1=3 := by
        have all : ∀ i,row i=2 ∨ row i=3 := by decide
        exact all _
      rcases cases with e|e
      · exact ⟨x.2.val,Or.inl (e ▸ h)⟩
      exact ⟨x.2.val,Or.inr (e ▸ h)⟩
    obtain ⟨j,hit,ne⟩ := second
    refine ⟨j,?_,hit⟩
    have np (a b : Fin 6) (left : G.Adj (Q.vertex a) x.2.val.val.val)
        (right : G.Adj (Q.vertex b) x.2.val.val.val) : a.val+1≠b.val :=
      fun eq=>ShortWindowDetours.no_lifted_extension P Q apart detour
        (CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ e=>e.symm)
          (liftOutside P Q apart) x.2.val.val x.2.val.property a b eq left.symm right.symm)
    have h1 := np j (row x.1) hit x.2.property
    have h2 := np (row x.1) j x.2.property hit
    unfold valid
    omega
  choose sel data using alternative
  let mark (x : D) := cell x.1 (sel x)
  have samePoint (x y : D) (eq : mark x=mark y) : x=y := by
    obtain ⟨ii,jj⟩ := distinct _ _ _ _ (data x).1 (data y).1 eq
    have a := x.2.property
    have b := y.2.property
    have c := (data x).2
    have e := (data y).2
    have b : line x.1 y.2.val := (congrArg (fun i=>line i y.2.val) ii).mpr b
    rw [←jj] at e
    have bounds : 0 < (row x.1).val ∧ (row x.1).val<5 := by
      have all : ∀ i,0 < (row i).val ∧ (row i).val<5 := by decide
      exact all _
    have same : x.2.val=y.2.val := by
      rcases (data x).1 with lt|gt
      · exact C16Shift.unique detour missing (sel x) (row x.1) (by change (sel x).val < (row x.1).val;omega)
          (decide_eq_true (Or.inr bounds.2)) _ _ c a e b
      exact C16Shift.unique detour missing (row x.1) (sel x) (by change (row x.1).val < (sel x).val;omega)
        (decide_eq_true (Or.inl bounds.1)) _ _ a c b e
    obtain ⟨i,xi,hx⟩ := x
    obtain ⟨j,yj,hy⟩ := y
    change i=j at ii
    change xi=yj at same
    subst j
    subst yj
    rfl
  have forbidden (x : D) : ¬G.Adj (Q.vertex (row (mark x).1)) (Q.vertex (mark x).2) := by
    intro edge
    let f := mark x
    have known (a b : Fin 6) (hit : C18ShiftCharge.present (k:=2) (q:=5) row f a b=true) :
        G.Adj (Q.vertex a) (Q.vertex b) := by
      rcases of_decide_eq_true hit with left|right|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact C16Rows.forward Q a b left
      · exact (C16Rows.forward Q b a right).symm
      · exact edge
      exact edge.symm
    rcases mapped _ _ (data x).1 with eq|code
    · change row (mark x).1=(mark x).2 at eq
      rw [eq] at edge
      exact G.irrefl edge
    exact C28LongChordRoute.excludes_attach G P Q apart (C18ShiftCharge.present (k:=2) (q:=5) row f)
      known (row x.1,sel x) code detour x.2.val ⟨x.2.property,(data x).2⟩
  let A := Σ i : Fin 2,{j : Fin 6 // G.Adj (Q.vertex (row i)) (Q.vertex j)}
  let pay : A ⊕ D → Fin 2 × Fin 6 := Sum.elim (fun x=>(x.1,x.2.val)) mark
  have split (a : A) (x : D) : pay (.inl a)≠pay (.inr x) := by
    intro eq
    have denied := forbidden x
    change (a.1,a.2.val)=mark x at eq
    rw [←eq] at denied
    exact denied a.2.property
  have inj : Function.Injective pay := by
    intro x y eq
    rcases x with ⟨i,j,h⟩|x <;> rcases y with ⟨a,b,e⟩|y
    · change (i,j)=(a,b) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rfl
    · exact (split _ _ eq).elim
    · exact (split _ _ eq.symm).elim
    exact congrArg Sum.inr (samePoint x y eq)
  have inside := Fintype.card_le_of_injective pay inj
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_sigma,
    Fintype.card_sigma] at inside
  change (∑ i : Fin 2,v i)+(∑ i : Fin 2,d i)≤12 at inside
  omega

#print axioms find
end Erdos556External.C14Center
