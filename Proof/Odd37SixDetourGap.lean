module
public meta import Lean.PrivateName
import all Odd39SixDetour
import all Odd37DoubleFour
import all Odd37SixDetourMixedMirror
import all Odd37SixDetourThreeContacts

namespace Erdos556External.Odd37SixDetourGap

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical
set_option autoImplicit false
universe u

macro "priorSix%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39SixDetour name.getId))

private theorem evenStar {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) (k : Fin 7)
    (full : contacts Q (Q.vertex k)=4)
    (noOdd : ∀ i : Fin 7,i.val%2=1 → ¬G.Adj (Q.vertex k) (Q.vertex i)) :
    ∀ i : Fin 7,i.val%2=0 → G.Adj (Q.vertex k) (Q.vertex i) := by
  classical
  let S := (Finset.univ : Finset (Fin 7)).filter (fun i=>G.Adj (Q.vertex k) (Q.vertex i))
  let E := (Finset.univ : Finset (Fin 7)).filter (fun i=>i.val%2=0)
  have subset : S⊆E := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra absent
    exact noOdd i (by omega) (Finset.mem_filter.mp hi).2
  have count : S.card=contacts Q (Q.vertex k) := (Fintype.card_subtype _).symm
  have eFour : E.card=4 := by decide
  have same : S=E := Finset.eq_of_subset_of_card_le subset (by omega)
  intro i even
  have mem : i∈E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,even⟩
  exact (Finset.mem_filter.mp (same.symm ▸ mem : i∈S)).2

private theorem almostStar {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7)
    (i : Fin 7) (large : 5≤contacts Q (Q.vertex i)) :
    ∃ k : Fin 7, ∀ j,j≠i → j≠k → G.Adj (Q.vertex i) (Q.vertex j) := by
  classical
  by_cases missing : ∃ k : Fin 7,k≠i ∧ ¬G.Adj (Q.vertex i) (Q.vertex k)
  · obtain ⟨k,ki,edgeK⟩ := missing
    refine ⟨k,?_⟩
    intro j ji jk
    by_contra edgeJ
    have few := (priorSix% Erdos556External.Odd39SixDetour.three_missing)
      G Q i k j ki.symm ji.symm jk.symm edgeK edgeJ
    omega
  exact ⟨i,fun j ji _=>Classical.byContradiction fun h=>missing ⟨j,ji,h⟩⟩

set_option maxHeartbeats 2500000 in
theorem bound {V : Type u} [Fintype V] {p δ h : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+15≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (whereAt : h=0 ∨ h=3) (b c : Exterior P Q apart) (different : b.val≠c.val)
    (i j one two : Fin 7) (centerOne : one.val=h+1) (centerTwo : two.val=h+2)
    (gap : h ≤ i.val ∧ i.val+1 < j.val ∧ j.val ≤ h+3)
    (bi : G.Adj (Q.vertex i) b.val.val) (bj : G.Adj (Q.vertex j) b.val.val)
    (ci : G.Adj (Q.vertex i) c.val.val) (cj : G.Adj (Q.vertex j) c.val.val) :
    contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex one)+
      contacts Q (Q.vertex two)≤16 := by
  classical
  let T := liftOutside P Q apart
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
  have sparse (w : Exterior P Q apart) : contacts Q w.val.val≤4 := by
    have small := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift w.val w.property
    change 2*contacts Q w.val.val≤8 at small
    omega
  have fullEven (w : Exterior P Q apart) (high : 4≤contacts Q w.val.val) :
      ∀ x : Fin 7,x.val%2=0 → G.Adj (Q.vertex x) w.val.val := by
    obtain ⟨e0,e2,e4,e6⟩ := (priorSix% Erdos556External.Odd39SixDetour.four_hits_even)
      G P Q apart detour w high
    intro x even
    have cases : x=0 ∨ x=2 ∨ x=4 ∨ x=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> symm <;> assumption
  have noNear (w : Exterior P Q apart) (x y : Fin 7)
      (hitX : G.Adj (Q.vertex x) w.val.val) (hitY : G.Adj (Q.vertex y) w.val.val) :
      x.val+1≠y.val := by
    intro step
    exact noLift (CommonNeighborExtension.consecutive symmetric T w.val w.property x y step hitX.symm hitY.symm)
  have third (w : Exterior P Q apart) (high : 3≤contacts Q w.val.val)
      (wi : G.Adj (Q.vertex i) w.val.val) (wj : G.Adj (Q.vertex j) w.val.val) :
      ∃ k,Odd37ThreeContactsOrder.Third i j k ∧ G.Adj (Q.vertex k) w.val.val := by
    let S := (Finset.univ : Finset (Fin 7)).filter (fun x=>G.Adj w.val.val (Q.vertex x))
    have size : 3≤S.card := by rw [show S.card=contacts Q w.val.val from (Fintype.card_subtype _).symm];exact high
    let A : Finset (Fin 7) := {i,j}
    have atMost : A.card≤2 := by
      by_cases same : i=j <;> simp [A,same]
    have out : ∃ k∈S,k∉A := by
      by_contra! sub
      have cap := Finset.card_le_card (show S⊆A from sub)
      omega
    obtain ⟨k,kS,free⟩ := out
    have wk : G.Adj (Q.vertex k) w.val.val := (Finset.mem_filter.mp kS).2.symm
    have ki : k≠i := fun eq=>free (Finset.mem_insert.mpr (.inl eq))
    have kj : k≠j := fun eq=>free (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr eq)))
    exact ⟨k,⟨ki,noNear w k i wk wi,noNear w i k wi wk,kj,noNear w k j wk wj,noNear w j k wj wk⟩,wk⟩
  have allStar (a : Fin 7) (full : contacts Q (Q.vertex a)=6) :
      ∀ j : Fin 7,j≠a → G.Adj (Q.vertex a) (Q.vertex j) :=
    fun j ne=>(priorSix% Erdos556External.Odd39SixDetour.contact_complete) G Q a j ne.symm full
  have bCap := sparse b
  have cCap := sparse c
  have qOne := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q one
  have qTwo := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q two
  by_contra! heavy
  have mixed (x y : Exterior P Q apart) (ne : x.val≠y.val)
      (xi : G.Adj (Q.vertex i) x.val.val) (xj : G.Adj (Q.vertex j) x.val.val)
      (yi : G.Adj (Q.vertex i) y.val.val) (yj : G.Adj (Q.vertex j) y.val.val)
      (high : 4≤contacts Q x.val.val) (low : contacts Q y.val.val≤3)
      (pay : 16<contacts Q x.val.val+contacts Q y.val.val+
        contacts Q (Q.vertex one)+contacts Q (Q.vertex two)) : False := by
    have even := fullEven x high
    have evenHit (k : Fin 7) (hit : G.Adj (Q.vertex k) x.val.val) : k.val%2=0 := by
      by_contra absent
      have cases : k=1 ∨ k=3 ∨ k=5 := by omega
      rcases cases with rfl|rfl|rfl
      · exact noNear x 0 1 (even 0 rfl) hit rfl
      · exact noNear x 2 3 (even 2 rfl) hit rfl
      exact noNear x 4 5 (even 4 rfl) hit rfl
    have iEven := evenHit i xi
    have jEven := evenHit j xj
    have xCap := sparse x
    have capOdd := (priorSix% Erdos556External.Odd39SixDetour.reduction_at_four)
      G P Q apart detour x high
    have yThree : 3≤contacts Q y.val.val := by
      rcases whereAt with left|right
      · have oneEq : one=1 := Fin.ext (by omega)
        rw [oneEq] at pay
        omega
      have twoEq : two=5 := Fin.ext (by omega)
      rw [twoEq] at pay
      omega
    obtain ⟨k,other,edgeK⟩ := third y yThree yi yj
    have ki : k.val≠i.val := fun e=>other.1 (Fin.ext e)
    have kj : k.val≠j.val := fun e=>other.2.2.2.1 (Fin.ext e)
    have ikNear := other.2.2.1
    have kiNear := other.2.1
    have jkNear := other.2.2.2.2.2
    have kjNear := other.2.2.2.2.1
    rcases whereAt with left|right
    · have iEq : i=0 := Fin.ext (by omega)
      have jEq : j=2 := Fin.ext (by omega)
      have oneEq : one=1 := Fin.ext (by omega)
      have twoEq : two=2 := Fin.ext (by omega)
      rw [oneEq,twoEq] at pay
      rw [oneEq] at qOne
      rw [twoEq] at qTwo
      have oddFull : contacts Q (Q.vertex 1)=4 := by omega
      have centerFull : contacts Q (Q.vertex 2)=6 := by omega
      have l := (priorSix% Erdos556External.Odd39SixDetour.left_chords_absent) G P Q apart detour x
        (even 0 rfl).symm (even 2 rfl).symm (even 4 rfl).symm
      have e1 := evenStar G Q 1 oddFull (by
        intro a odd
        have cases : a=1 ∨ a=3 ∨ a=5 := by omega
        rcases cases with rfl|rfl|rfl
        · exact fun edge=>G.irrefl edge
        · exact l.1
        exact l.2)
      have kval : k.val=4 ∨ k.val=5 ∨ k.val=6 := by
        subst i j
        have := k.isLt
        omega
      have otherY : G.Adj y.val.val (Q.vertex 4) ∨ G.Adj y.val.val (Q.vertex 5) ∨
          G.Adj y.val.val (Q.vertex 6) := by
        rcases kval with hit|hit|hit
        · exact .inl ((show k=4 from Fin.ext hit) ▸ edgeK.symm)
        · exact .inr (.inl ((show k=5 from Fin.ext hit) ▸ edgeK.symm))
        exact .inr (.inr ((show k=6 from Fin.ext hit) ▸ edgeK.symm))
      exact detour (Odd37SixDetourMixed.extend_left G minimum margin P Q apart standard x y ne
        (even 0 rfl).symm (even 2 rfl).symm (even 4 rfl).symm (even 6 rfl).symm
        (iEq ▸ yi.symm) (jEq ▸ yj.symm) otherY low (allStar 2 centerFull) e1)
    have iEq : i=4 := Fin.ext (by omega)
    have jEq : j=6 := Fin.ext (by omega)
    have oneEq : one=4 := Fin.ext (by omega)
    have twoEq : two=5 := Fin.ext (by omega)
    rw [oneEq,twoEq] at pay
    rw [oneEq] at qOne
    rw [twoEq] at qTwo
    have oddFull : contacts Q (Q.vertex 5)=4 := by omega
    have centerFull : contacts Q (Q.vertex 4)=6 := by omega
    have r := (priorSix% Erdos556External.Odd39SixDetour.right_chords_absent) G P Q apart detour x
      (even 2 rfl).symm (even 4 rfl).symm (even 6 rfl).symm
    have e5 := evenStar G Q 5 oddFull (by
      intro a odd
      have cases : a=1 ∨ a=3 ∨ a=5 := by omega
      rcases cases with rfl|rfl|rfl
      · exact r.2
      · exact r.1
      exact fun edge=>G.irrefl edge)
    have kval : k.val=0 ∨ k.val=1 ∨ k.val=2 := by
      subst i j
      have := k.isLt
      omega
    have otherY : G.Adj y.val.val (Q.vertex 0) ∨ G.Adj y.val.val (Q.vertex 1) ∨
        G.Adj y.val.val (Q.vertex 2) := by
      rcases kval with hit|hit|hit
      · exact .inl ((show k=0 from Fin.ext hit) ▸ edgeK.symm)
      · exact .inr (.inl ((show k=1 from Fin.ext hit) ▸ edgeK.symm))
      exact .inr (.inr ((show k=2 from Fin.ext hit) ▸ edgeK.symm))
    exact detour (Odd37SixDetourMixed.extend_right G minimum margin P Q apart standard x y ne
      (even 0 rfl).symm (even 2 rfl).symm (even 4 rfl).symm (even 6 rfl).symm
      (iEq ▸ yi.symm) (jEq ▸ yj.symm) otherY low (allStar 4 centerFull) e5)
  by_cases bHigh : 4≤contacts Q b.val.val
  · by_cases cHigh : 4≤contacts Q c.val.val
    · exact Odd37DoubleFour.exclude G minimum margin P Q apart standard detour b c
        (fun eq=>different (congrArg Subtype.val eq)) (fullEven b bHigh) (fullEven c cHigh) bCap cCap
    exact mixed b c different bi bj ci cj bHigh (by omega) heavy
  by_cases cHigh : 4≤contacts Q c.val.val
  · exact mixed c b different.symm ci cj bi bj cHigh (by omega) (by omega)
  have propose (w : Exterior P Q apart) (wi : G.Adj (Q.vertex i) w.val.val)
      (wj : G.Adj (Q.vertex j) w.val.val) (three : 3≤contacts Q w.val.val) : False := by
    obtain ⟨k,thirdProof,edgeK⟩ := third w three wi wj
    by_cases atOne : contacts Q (Q.vertex one)=6
    · have lowTwo : 5≤contacts Q (Q.vertex two) := by omega
      obtain ⟨missed,nearFull⟩ := almostStar G Q two lowTwo
      exact detour (Odd37SixDetourThreeContacts.extend G P Q apart h whereAt one two missed
        (.inl ⟨centerOne,centerTwo⟩) (allStar one atOne) nearFull w i j k gap thirdProof wi wj edgeK)
    have atTwo : contacts Q (Q.vertex two)=6 := by omega
    have lowOne : 5≤contacts Q (Q.vertex one) := by omega
    obtain ⟨missed,nearFull⟩ := almostStar G Q one lowOne
    exact detour (Odd37SixDetourThreeContacts.extend G P Q apart h whereAt two one missed
      (.inr ⟨centerTwo,centerOne⟩) (allStar two atTwo) nearFull w i j k gap thirdProof wi wj edgeK)
  by_cases bThree : 3≤contacts Q b.val.val
  · exact propose b bi bj bThree
  exact propose c ci cj (by omega)

#print axioms bound
end Erdos556External.Odd37SixDetourGap
