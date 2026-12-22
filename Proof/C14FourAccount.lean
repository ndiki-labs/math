module
import all C14FourDodge
import all C14FourRates
import all C14FourCover

namespace Erdos556External.C14FourRecruit
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
set_option autoImplicit false
universe u

def Shared {V : Type u} {p : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (i j : Fin 5) (b c : Exterior P Q apart) : Prop :=
  b≠c ∧ G.Adj (Q.vertex i) b.val.val ∧ G.Adj (Q.vertex j) b.val.val ∧
    G.Adj (Q.vertex i) c.val.val ∧ G.Adj (Q.vertex j) c.val.val

def Target {V : Type u} {p : Nat} {G : SimpleGraph V}
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j) : Prop :=
  ∃ i j : Fin 5,i.val+1<j.val ∧ i≠2 ∧ j≠2 ∧ ∃ b c : Exterior P Q apart,Shared i j b c

end Erdos556External.C14FourRecruit

namespace Erdos556External.C14FourAccount
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open ThreeSegmentFan (Exterior)
open PathDoubleSweep (contacts)
open C14FourRates C14FourDodge C14FourCover C14FourRecruit
open C16SparseTally (pair)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2800000
universe u

private def live {Z : Type u} (g h : Bool) (y x : Z) : Prop := (g || h)=true ∨ x≠y

private theorem refund {Z : Type u} [Fintype Z] (g h : Bool) (y : Z) :
    Fintype.card {x : Z // live g h y x}+rebate g h ≤ Fintype.card Z := by
  classical
  let W := {x : Z // live g h y x}
  have injective : Function.Injective (fun w : W=>w.val) := fun _ _ eq=>Subtype.ext eq
  unfold rebate
  split
  · exact Fintype.card_le_of_injective _ injective
  rename_i off
  let emit : Option W→Z := fun w=>w.elim y Subtype.val
  have once : Function.Injective emit := by
    intro a b same
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => exact (b.property.elim off (fun ne=>ne same.symm)).elim
    | some a =>
      cases b with
      | none => exact (a.property.elim off (fun ne=>ne same)).elim
      | some b => exact congrArg some (Subtype.ext same)
  have count := Fintype.card_le_of_injective emit once
  rwa [Fintype.card_option] at count

theorem total {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬OutsideExtension P Q) (y : Exterior P Q apart) (mid : G.Adj (Q.vertex 2) y.val.val)
    (missing : ¬Target (G:=G) P Q apart) :
    5*δ ≤ (∑ i : Fin 5,contacts P (C16Rows.vertex y (rows i))) + Fintype.card (Exterior P Q apart)+
      room (decide (G.Adj (Q.vertex 0) (Q.vertex 4))) (decide (G.Adj (Q.vertex 1) (Q.vertex 3)))
        (decide (G.Adj (Q.vertex 0) y.val.val)) (decide (G.Adj (Q.vertex 4) y.val.val)) := by
  classical
  let Z := Exterior P Q apart
  let W (i : Fin 5) := C16Rows.vertex y (rows i)
  let line (i : Fin 5) (x : Z) := G.Adj (W i) x.val.val
  let a := decide (G.Adj (Q.vertex 0) (Q.vertex 3))
  let b := decide (G.Adj (Q.vertex 1) (Q.vertex 4))
  let c := decide (G.Adj (Q.vertex 0) (Q.vertex 4))
  let d := decide (G.Adj (Q.vertex 1) (Q.vertex 3))
  let e := decide (G.Adj (Q.vertex 0) (Q.vertex 2))
  let f := decide (G.Adj (Q.vertex 2) (Q.vertex 4))
  let g := decide (G.Adj (Q.vertex 0) y.val.val)
  let h := decide (G.Adj (Q.vertex 4) y.val.val)
  have safe (yes : d=true) : g=false ∧ h=false := by
    have hit : G.Adj (Q.vertex 1) (Q.vertex 3) := of_decide_eq_true yes
    exact ⟨decide_eq_false (fun edge=>no0213 absent y edge mid hit),
      decide_eq_false (fun edge=>no2413 absent y mid edge hit)⟩
  have paid := rates a b c d e f g h safe
  have used (i : Fin 5) (x : Z) (hit : line i x) : live g h y x := by
    by_cases eq : x=y
    · subst x
      left
      fin_cases i
      · exact Bool.or_eq_true_iff.mpr (Or.inl (show g=true from decide_eq_true hit))
      · exact (no1201 absent y hit mid).elim
      · exact (G.irrefl hit).elim
      · exact (no2301 absent y mid hit).elim
      exact Bool.or_eq_true_iff.mpr (Or.inr (show h=true from decide_eq_true hit))
    exact Or.inr eq
  have accepted (i j : Fin 5) (lt : i<j) (x : Z) (left : line i x) (right : line j x) :
      keep a b e f (i,j)=true := by
    have opts : ∀ i j : Fin 5,i<j→
        (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨ (i=0 ∧ j=4) ∨
        (i=1 ∧ j=2) ∨ (i=1 ∧ j=3) ∨ (i=1 ∧ j=4) ∨ (i=2 ∧ j=3) ∨
        (i=2 ∧ j=4) ∨ (i=3 ∧ j=4) := by decide
    rcases opts i j lt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (no0101 absent x left right).elim
    · exact (separate absent y mid 0 (by decide) x left right).elim
    · change (!b)=true
      rw [show b=false from decide_eq_false (no0314 absent x left right)]
      rfl
    · rfl
    · exact (separate absent y mid 1 (by decide) x left right).elim
    · change (!(e || f))=true
      rw [show e=false from decide_eq_false (no1302 absent x left right),
          show f=false from decide_eq_false (no1324 absent x left right)]
      rfl
    · change (!a)=true
      rw [show a=false from decide_eq_false (no1403 absent x left right)]
      rfl
    · exact (separate absent y mid 3 (by decide) x right left).elim
    · exact (separate absent y mid 4 (by decide) x right left).elim
    exact (no3401 absent x left right).elim
  have ready (x : Z) : ∃ i,∀ j,line j x → line i x := by
    by_cases some : ∃ i,line i x
    · obtain ⟨i,hit⟩ := some
      exact ⟨i,fun _ _=>hit⟩
    exact ⟨0,fun j hit=>(some ⟨j,hit⟩).elim⟩
  choose key ok using ready
  have chosen (i : Fin 5) (x : Z) (hit : line i x) : line (key x) x := ok x i hit
  have permitted (i : Fin 5) (x : Z) (hit : line i x) (ne : i≠key x) :
      keep a b e f (pair i (key x))=true := by
    have other := chosen i x hit
    unfold pair
    split_ifs with lt
    · exact accepted _ _ lt x hit other
    exact accepted _ _ (lt_of_le_of_ne (le_of_not_gt lt) ne.symm) x other hit
  have original (i : Fin 5) (ne : i≠2) : W i=Q.vertex i := by
    unfold W rows
    rw [ite_eq_right ne]
    exact C16Rows.base y i
  have shapes : ∀ a b e f : Bool,∀ i j : Fin 5,keep a b e f (i,j)=true→
      i.val+1<j.val ∧ i≠2 ∧ j≠2 := by decide +kernel
  have unique (i j : Fin 5) (_ : i<j) (good : keep a b e f (i,j)=true)
      (x z : Z) (ix : line i x) (jx : line j x) (iz : line i z) (jz : line j z) : x=z := by
    obtain ⟨far,ni,nj⟩ := shapes _ _ _ _ _ _ good
    unfold line at ix jx iz jz
    rw [original i ni] at ix iz
    rw [original j nj] at jx jz
    by_contra diff
    exact missing ⟨i,j,far,ni,nj,x,z,diff,ix,jx,iz,jz⟩
  have external := C16SparseTally.score line (live g h y) (keep a b e f) used key chosen permitted unique
  have possible (i j : Fin 5) (hit : G.Adj (W i) (Q.vertex j)) :
      permit a b c d e f g h i j=true := by
    fin_cases i <;> fin_cases j
    · exact (G.irrefl hit).elim
    · rfl
    · exact show e=true from decide_eq_true hit
    · exact show a=true from decide_eq_true hit
    · exact show c=true from decide_eq_true hit
    · rfl
    · exact (G.irrefl hit).elim
    · rfl
    · exact show d=true from decide_eq_true hit
    · exact show b=true from decide_eq_true hit
    · exact show g=true from decide_eq_true hit.symm
    · exact (no1201 absent y hit.symm mid).elim
    · rfl
    · exact (no2301 absent y mid hit.symm).elim
    · exact show h=true from decide_eq_true hit.symm
    · exact show a=true from decide_eq_true hit.symm
    · exact show d=true from decide_eq_true hit.symm
    · rfl
    · exact (G.irrefl hit).elim
    · rfl
    · exact show c=true from decide_eq_true hit.symm
    · exact show b=true from decide_eq_true hit.symm
    · exact show f=true from decide_eq_true hit.symm
    · rfl
    exact (G.irrefl hit).elim
  let A := Σ i : Fin 5,{j : Fin 5 // G.Adj (W i) (Q.vertex j)}
  let B := {u : Fin 5×Fin 5 // permit a b c d e f g h u.1 u.2=true}
  let map (x : A) : B := ⟨(x.1,x.2.val),possible _ _ x.2.property⟩
  have injective : Function.Injective map := by
    rintro ⟨i,j,r⟩ ⟨l,k,s⟩ eq
    have same : (i,j)=(l,k) := congrArg (fun x : B=>x.val) eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    rfl
  have internal := Fintype.card_le_of_injective map injective
  rw [Fintype.card_sigma] at internal
  change (∑ i : Fin 5,contacts Q (W i))≤Fintype.card B at internal
  have one (i : Fin 5) : δ≤contacts P (W i)+contacts Q (W i)+Fintype.card {z : Z // line i z} := by
    let x : Outside P := ⟨W i,fun j=>C16Rows.outside y j (rows i)⟩
    have lo := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at lo
    exact lo
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total
  let D := {u : Fin 5×Fin 5 // u.1<u.2 ∧ keep a b e f u=true}
  change Fintype.card B+Fintype.card D≤room c d g h+rebate g h at paid
  change (∑ i : Fin 5,Fintype.card {z : Z // line i z})≤
    Fintype.card {z : Z // live g h y z}+Fintype.card D at external
  have count := refund g h y
  change Fintype.card {z : Z // live g h y z}+rebate g h≤Fintype.card Z at count
  change 5*δ ≤ (∑ i : Fin 5,contacts P (W i))+Fintype.card Z+room c d g h
  omega

#print axioms total
end Erdos556External.C14FourAccount
