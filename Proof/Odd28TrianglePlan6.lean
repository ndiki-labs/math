module
import all Odd28TriangleOutside6
import all Odd34TriangleOrder10

namespace Erdos556External.Odd28TrianglePlan6
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open Odd34TriangleOrder10 (labelled)
open Odd34TriangleCertificates10 (Edge Certificate augment)
open scoped Classical
set_option autoImplicit false
universe u

def slot {q : Nat} (h : Fin (q-2)) (r : Fin 4) : Fin (q+1) :=
  ⟨h.val+r.val,by have hBound:=h.isLt;have rBound:=r.isLt;omega⟩

def Recruit {V : Type u} {p q : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j) : Prop :=
  ∀ (source : Outside P) (h : Fin (q-2)) (used : Finset (Exterior P Q apart)), used.card≤2 →
    ∃ (x : Exterior P Q apart) (r : Fin 4),
      G.Adj source.val x.val.val ∧ G.Adj (Q.vertex (slot h r)) x.val.val ∧ x∉used

theorem recruit {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : p+33≤2*δ) (width : 3≤q ∧ q≤6)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z) (noStandard : ¬Extends P)
    (score : Fin (q-2)→Nat) (roof : ∀ h,score h≤16)
    (covered : ∀ (h : Fin (q-2)) (U : Finset (Exterior P Q apart)),
      (∀ z∈U,∀ r,¬G.Adj (Q.vertex (slot h r)) z.val.val) → U.card+(q+6)≤score h) :
    Recruit G P Q apart := by
  classical
  intro source h used small
  let Z := Exterior P Q apart
  let raw : Finset Z := Finset.univ.filter (fun z=>G.Adj source.val z.val.val)
  have abundant := Odd28TriangleOutside6.count G P Q apart minimum stock free noStandard source raw (fun z=>by simp [raw])
  let fresh := raw \ used
  have losses : raw.card≤fresh.card+used.card := by
    have eq := Finset.card_sdiff_add_card_inter raw used
    have diff := Finset.card_le_card (show raw∩used⊆used from Finset.inter_subset_right)
    change raw.card≤(raw \ used).card+used.card
    omega
  by_contra! noPair
  have misses := covered h fresh (fun z present r edge =>
    (Finset.mem_sdiff.mp present).2 (noPair z r (Finset.mem_filter.mp (Finset.mem_sdiff.mp present).1).2 edge))
  have bound := roof h
  omega

private def into {q : Nat} (n : Nat) (E : Edge (q+1)) : Edge (q+1+n) := fun i j=>
  if old : i.val<q+1 ∧ j.val<q+1 then E ⟨i.val,old.1⟩ ⟨j.val,old.2⟩ else false

structure Two (q : Nat) where
  left : Fin (q+1)
  right : Option (Fin (q+1))
  nearLeft : Fin (q-2)
  nearRight : Fin (q-2)
  routes : Fin 4→Fin 4→Certificate q (q+1+2)

def Two.rightLabel {q : Nat} (D : Two q) : Fin (q+1+2) :=
  match D.right with
  | some b => b.castAdd 2
  | none => (0 : Fin 2).natAdd (q+1)

private def Two.edges {q : Nat} (D : Two q) (E : Edge (q+1)) (r s : Fin 4) : Edge (q+1+2) :=
  let x := (0 : Fin 2).natAdd (q+1)
  let y := (1 : Fin 2).natAdd (q+1)
  augment (augment (augment (augment (into 2 E) (D.left.castAdd 2) x)
    D.rightLabel y) ((slot D.nearLeft r).castAdd 2) x) ((slot D.nearRight s).castAdd 2) y

def Two.check {q : Nat} (D : Two q) (E : Edge (q+1)) : Bool :=
  (List.finRange 4).all (fun r=>(List.finRange 4).all (fun s=>
    Odd34TriangleCertificates10.check (n:=2) (D.edges E r s) (D.routes r s)))

structure Three (q : Nat) where
  left : Fin (q+1)
  middle : Fin (q+1)
  right : Fin (q+1)
  nearLeft : Fin (q-2)
  nearMiddle : Fin (q-2)
  nearRight : Fin (q-2)
  routes : Fin 4→Fin 4→Fin 4→Certificate q (q+1+3)

private def Three.edges {q : Nat} (D : Three q) (E : Edge (q+1)) (r s t : Fin 4) : Edge (q+1+3) :=
  let x := (0 : Fin 3).natAdd (q+1)
  let y := (1 : Fin 3).natAdd (q+1)
  let z := (2 : Fin 3).natAdd (q+1)
  augment (augment (augment (augment (augment (augment (into 3 E) (D.left.castAdd 3) x)
    (D.middle.castAdd 3) y) (D.right.castAdd 3) z) ((slot D.nearLeft r).castAdd 3) x)
    ((slot D.nearMiddle s).castAdd 3) y) ((slot D.nearRight t).castAdd 3) z

def Three.check {q : Nat} (D : Three q) (E : Edge (q+1)) : Bool :=
  (List.finRange 4).all (fun r=>(List.finRange 4).all (fun s=>(List.finRange 4).all (fun t=>
    Odd34TriangleCertificates10.check (n:=3) (D.edges E r s t) (D.routes r s t))))

private theorem augmented {V : Type u} {p q n : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b) (extra : Fin n→Exterior P Q apart)
    (E : Edge (q+1+n)) (u v : Fin (q+1+n))
    (known : ∀ i j,E i j=true→G.Adj (labelled P Q apart extra i).val (labelled P Q apart extra j).val)
    (edge : G.Adj (labelled P Q apart extra u).val (labelled P Q apart extra v).val) :
    ∀ i j,augment E u v i j=true→G.Adj (labelled P Q apart extra i).val (labelled P Q apart extra j).val := by
  intro i j data
  rcases Bool.or_eq_true_iff.mp data with old|new
  · exact known i j old
  rcases (of_decide_eq_true new : (i=u ∧ j=v) ∨ (i=v ∧ j=u)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact edge
  exact edge.symm

private theorem liftBase {V : Type u} {p q n : Nat} {G : SimpleGraph V} (P : Path G.Adj (p+1))
    (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b) (extra : Fin n→Exterior P Q apart)
    (E : Edge (q+1)) (actual : ∀ i j,E i j=true→G.Adj (Q.vertex i) (Q.vertex j)) :
    ∀ i j,into n E i j=true→G.Adj (labelled P Q apart extra i).val (labelled P Q apart extra j).val := by
  intro i j h
  unfold into at h
  split at h
  · rename_i fits
    rw [Odd33TriangleMask9.labelQ G P Q apart extra i fits.1,
      Odd33TriangleMask9.labelQ G P Q apart extra j fits.2]
    exact actual _ _ h
  contradiction

private theorem labelled_base {V : Type u} {p q n : Nat} {G : SimpleGraph V} (P : Path G.Adj (p+1))
    (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b) (extra : Fin n→Exterior P Q apart)
    (i : Fin (q+1)) : (labelled P Q apart extra (i.castAdd n)).val=Q.vertex i := by
  rw [labelled,Fin.addCases_left]
  rfl

private theorem labelled_extra {V : Type u} {p q n : Nat} {G : SimpleGraph V} (P : Path G.Adj (p+1))
    (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b) (extra : Fin n→Exterior P Q apart)
    (i : Fin n) : (labelled P Q apart extra (i.natAdd (q+1))).val=(extra i).val.val := by
  rw [labelled,Fin.addCases_right]

theorem Two.execute {V : Type u} {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z) (absent : ¬OutsideExtension P Q)
    (recruit : Recruit G P Q apart) (E : Edge (q+1)) (actual : ∀ i j,E i j=true→G.Adj (Q.vertex i) (Q.vertex j))
    (D : Two q) (valid : D.check E=true) : False := by
  classical
  let base (a : Fin (q+1)) : Outside P := ⟨Q.vertex a,fun i=>apart i a⟩
  obtain ⟨x,r,firstX,hitX,_⟩ := recruit (base D.left) D.nearLeft ∅ (by simp)
  let right := (D.right.map base).getD x.val
  obtain ⟨y,s,firstY,hitY,unused⟩ := recruit right D.nearRight {x} (by simp)
  have different : y≠x := by simpa using unused
  let extra (i : Fin 2) := if i=0 then x else y
  have once : Function.Injective extra := by
    intro i j same
    have options (k : Fin 2) : k=0 ∨ k=1 := by omega
    rcases options i with rfl|rfl <;> rcases options j with rfl|rfl <;> simp_all [extra,Ne.symm different]
  have rightEq : (labelled P Q apart extra D.rightLabel).val=right.val := by
    cases r : D.right with
    | some b =>
      rw [Two.rightLabel,r,labelled_base]
      simp [right,r,base]
    | none =>
      rw [Two.rightLabel,r,labelled_extra]
      simp [right,r,extra]
  have firstX' : G.Adj (labelled P Q apart extra (D.left.castAdd 2)).val
      (labelled P Q apart extra ((0 : Fin 2).natAdd (q+1))).val := by
    simpa [labelled_base,labelled_extra,extra,base] using firstX
  have firstY' : G.Adj (labelled P Q apart extra D.rightLabel).val
      (labelled P Q apart extra ((1 : Fin 2).natAdd (q+1))).val := by
    simpa [rightEq,labelled_extra,extra] using firstY
  have hitX' : G.Adj (labelled P Q apart extra ((slot D.nearLeft r).castAdd 2)).val
      (labelled P Q apart extra ((0 : Fin 2).natAdd (q+1))).val := by
    simpa [labelled_base,labelled_extra,extra] using hitX
  have hitY' : G.Adj (labelled P Q apart extra ((slot D.nearRight s).castAdd 2)).val
      (labelled P Q apart extra ((1 : Fin 2).natAdd (q+1))).val := by
    simpa [labelled_base,labelled_extra,extra] using hitY
  apply Odd34TriangleCertificates10.realize G P Q apart extra once free absent (D.routes r s)
  · exact augmented G P Q apart extra _ _ _
      (augmented G P Q apart extra _ _ _
        (augmented G P Q apart extra _ _ _
          (augmented G P Q apart extra _ _ _ (liftBase P Q apart extra E actual) firstX') firstY') hitX') hitY'
  exact List.all_eq_true.mp (List.all_eq_true.mp valid r (List.mem_finRange _)) s (List.mem_finRange _)

theorem Three.execute {V : Type u} {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z) (absent : ¬OutsideExtension P Q)
    (recruit : Recruit G P Q apart) (E : Edge (q+1)) (actual : ∀ i j,E i j=true→G.Adj (Q.vertex i) (Q.vertex j))
    (D : Three q) (valid : D.check E=true) : False := by
  classical
  let base (a : Fin (q+1)) : Outside P := ⟨Q.vertex a,fun i=>apart i a⟩
  obtain ⟨x,r,firstX,hitX,_⟩ := recruit (base D.left) D.nearLeft ∅ (by simp)
  obtain ⟨y,s,firstY,hitY,unusedY⟩ := recruit (base D.middle) D.nearMiddle {x} (by simp)
  obtain ⟨z,t,firstZ,hitZ,unusedZ⟩ := recruit (base D.right) D.nearRight {x,y}
    ((Finset.card_insert_le _ _).trans (by simp))
  have diffXY : y≠x := by simpa using unusedY
  have diffXZ : z≠x := fun eq=>unusedZ (by simp [eq])
  have diffYZ : z≠y := fun eq=>unusedZ (by simp [eq])
  let extra (i : Fin 3) := if i=0 then x else if i=1 then y else z
  have once : Function.Injective extra := by
    intro i j same
    have options (k : Fin 3) : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases options i with rfl|rfl|rfl <;> rcases options j with rfl|rfl|rfl <;>
      simp_all [extra,Ne.symm diffXY,Ne.symm diffXZ,Ne.symm diffYZ]
  have e0 : extra 0=x := by simp [extra]
  have e1 : extra 1=y := by simp [extra]
  have e2 : extra 2=z := by simp [extra]
  have firstX' : G.Adj (labelled P Q apart extra (D.left.castAdd 3)).val
      (labelled P Q apart extra ((0 : Fin 3).natAdd (q+1))).val := by
    simpa [labelled_base,labelled_extra,e0,base] using firstX
  have firstY' : G.Adj (labelled P Q apart extra (D.middle.castAdd 3)).val
      (labelled P Q apart extra ((1 : Fin 3).natAdd (q+1))).val := by
    simpa [labelled_base,labelled_extra,e1,base] using firstY
  have firstZ' : G.Adj (labelled P Q apart extra (D.right.castAdd 3)).val
      (labelled P Q apart extra ((2 : Fin 3).natAdd (q+1))).val := by
    simpa [labelled_base,labelled_extra,e2,base] using firstZ
  have hitX' : G.Adj (labelled P Q apart extra ((slot D.nearLeft r).castAdd 3)).val
      (labelled P Q apart extra ((0 : Fin 3).natAdd (q+1))).val := by
    simpa [labelled_base,labelled_extra,e0] using hitX
  have hitY' : G.Adj (labelled P Q apart extra ((slot D.nearMiddle s).castAdd 3)).val
      (labelled P Q apart extra ((1 : Fin 3).natAdd (q+1))).val := by
    simpa [labelled_base,labelled_extra,e1] using hitY
  have hitZ' : G.Adj (labelled P Q apart extra ((slot D.nearRight t).castAdd 3)).val
      (labelled P Q apart extra ((2 : Fin 3).natAdd (q+1))).val := by
    simpa [labelled_base,labelled_extra,e2] using hitZ
  apply Odd34TriangleCertificates10.realize G P Q apart extra once free absent (D.routes r s t)
  · exact augmented G P Q apart extra _ _ _
      (augmented G P Q apart extra _ _ _
        (augmented G P Q apart extra _ _ _
          (augmented G P Q apart extra _ _ _
            (augmented G P Q apart extra _ _ _
              (augmented G P Q apart extra _ _ _ (liftBase P Q apart extra E actual) firstX') firstY') firstZ')
            hitX') hitY') hitZ'
  exact List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp valid r (List.mem_finRange _)) s (List.mem_finRange _))
    t (List.mem_finRange _)

#print axioms recruit
#print axioms Two.execute
#print axioms Three.execute
end Erdos556External.Odd28TrianglePlan6
