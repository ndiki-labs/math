module
import all Odd36SixDetourRoutes

namespace Erdos556External.Odd36SixDetourScore

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd36SixDetourPlans
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem sum_four (f : Fin 4 → Nat) : (∑ i : Fin 4,f i)=fourSum f := by
  have set : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide +kernel
  rw [set,Finset.sum_insert (by decide : (0:Fin 4)∉({1,2,3}:Finset (Fin 4))),
    Finset.sum_insert (by decide : (1:Fin 4)∉({2,3}:Finset (Fin 4))),
    Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton]
  unfold fourSum
  omega

private def pair (i j : Fin 4) : Fin 4×Fin 4 := if i<j then (i,j) else (j,i)

private theorem pair_sum (i j : Fin 4) : (pair i j).1.val+(pair i j).2.val=i.val+j.val := by
  unfold pair
  split_ifs <;> simp [Nat.add_comm]

private theorem pair_lt (i j : Fin 4) (different : i≠j) : (pair i j).1<(pair i j).2 := by
  unfold pair
  split_ifs with same
  · exact same
  exact lt_of_le_of_ne (le_of_not_gt same) different.symm

theorem score {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (D : Plan) (side : Bool) (valid : Valid D)
    (free : ∀ e∈D.need,e∉Odd37SixDetourMissing.missing G Q) (detour : ¬OutsideExtension P Q)
    (noRepeat : AtWindow D side → ∀ i j : Fin 4, i<j → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex (pick D side i)) z.val.val → G.Adj (Q.vertex (pick D side j)) z.val.val →
      G.Adj (Q.vertex (pick D side i)) w.val.val → G.Adj (Q.vertex (pick D side j)) w.val.val → z=w) :
    (∑ i : Fin 4,Fintype.card {z : Exterior P Q apart // G.Adj (Q.vertex (pick D side i)) z.val.val})≤
      Fintype.card (Exterior P Q apart)+(residue D side).card ∧
      ∀ z : Exterior P Q apart,
        (∀ i : Fin 4,¬G.Adj (Q.vertex (pick D side i)) z.val.val) →
        (∑ i : Fin 4,Fintype.card {z : Exterior P Q apart // G.Adj (Q.vertex (pick D side i)) z.val.val})<
          Fintype.card (Exterior P Q apart)+(residue D side).card := by
  classical
  let Z := Exterior P Q apart
  let line (i : Fin 4) (z : Z) := G.Adj (Q.vertex (pick D side i)) z.val.val
  let key (z : Z) : Fin 4 := if h : ∃ i,line i z then Classical.choose h else 0
  have chosen (i : Fin 4) (z : Z) (hit : line i z) : line (key z) z := by
    have present : ∃ j,line j z := ⟨i,hit⟩
    change line (if h : ∃ j,line j z then Classical.choose h else 0) z
    rw [dite_eq_left present]
    exact Classical.choose_spec present
  have unresolved (i j : Fin 4) (ordered : i<j) (z : Z)
      (a : line i z) (b : line j z) : (i,j)∈residue D side := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,ordered,?_⟩
    cases lookup : lookupRoute D (pick D side i) (pick D side j) with
    | none => rfl
    | some order =>
      have checked := valid.2.2.2.1 side i j ordered
      unfold PairValid at checked
      rw [lookup] at checked
      exact (detour (Odd36SixDetourRoutes.insert G P Q apart D free checked z a b)).elim
  have both (i j : Fin 4) (z : Z) (a : line i z) (b : line j z) :
      line (pair i j).1 z ∧ line (pair i j).2 z := by
    unfold pair
    split_ifs
    · exact ⟨a,b⟩
    exact ⟨b,a⟩
  have inResidue (i j : Fin 4) (different : i≠j) (z : Z) (a : line i z) (b : line j z) :
      pair i j∈residue D side := by
    have links := both i j z a b
    exact unresolved _ _ (pair_lt i j different) z links.1 links.2
  have atWindow (e : Fin 4×Fin 4) (member : e∈residue D side) : AtWindow D side := by
    obtain ⟨_,ordered,none⟩ := Finset.mem_filter.mp member
    have lookup := Option.isNone_iff_eq_none.mp none
    have checked := valid.2.2.2.1 side e.1 e.2 ordered
    unfold PairValid at checked
    rwa [lookup] at checked
  let TypeOfPair := {e : Fin 4×Fin 4 // e∈residue D side}
  let project (x : Σ i : Fin 4,{z : Z // line i z}) : Z ⊕ TypeOfPair :=
    if same : x.1=key x.2.val then Sum.inl x.2.val
    else Sum.inr ⟨pair x.1 (key x.2.val),inResidue _ _ same _ x.2.property
      (chosen _ _ x.2.property)⟩
  have injective : Function.Injective project := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    by_cases ix : i=key x.val
    · by_cases jy : j=key y.val
      · simp only [project,ix,jy,dite_eq_left,Sum.inl.injEq] at eq
        have same := ix.trans ((congrArg key eq).trans jy.symm)
        subst j
        exact congrArg (Sigma.mk i) (Subtype.ext eq)
      simp [project,ix,jy] at eq
    by_cases jy : j=key y.val
    · simp [project,ix,jy] at eq
    have projI : project ⟨i,x⟩ =
        Sum.inr (⟨pair i (key x.val),inResidue _ _ ix _ x.property (chosen _ _ x.property)⟩ : TypeOfPair) := by
      dsimp only [project]
      rw [dite_eq_right ix]
    have projJ : project ⟨j,y⟩ =
        Sum.inr (⟨pair j (key y.val),inResidue _ _ jy _ y.property (chosen _ _ y.property)⟩ : TypeOfPair) := by
      dsimp only [project]
      rw [dite_eq_right jy]
    rw [projI,projJ] at eq
    have pairEq : pair i (key x.val)=pair j (key y.val) :=
      congrArg Subtype.val (Sum.inr.inj eq)
    have inSet := inResidue i (key x.val) ix x.val x.property (chosen _ _ x.property)
    have linksX := both i (key x.val) x.val x.property (chosen _ _ x.property)
    have linksY := both j (key y.val) y.val y.property (chosen _ _ y.property)
    rw [←pairEq] at linksY
    have same : x.val=y.val := noRepeat (atWindow _ inSet) _ _ (pair_lt _ _ ix)
      x.val y.val linksX.1 linksX.2 linksY.1 linksY.2
    have compare := congrArg (fun ij : Fin 4×Fin 4=>ij.1.val+ij.2.val) pairEq
    rw [pair_sum,pair_sum,same] at compare
    have ij : i=j := Fin.ext (by omega)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext same)
  have bound := Fintype.card_le_of_injective project injective
  rw [Fintype.card_sigma,Fintype.card_sum,Fintype.card_coe] at bound
  refine ⟨bound,?_⟩
  intro z excluded
  have notOnto : ¬Function.Surjective project := by
    intro onto
    obtain ⟨⟨i,x⟩,eq⟩ := onto (Sum.inl z)
    by_cases same : i=key x.val
    · have xz : x.val=z := by simpa [project,same] using eq
      exact excluded i (xz ▸ x.property)
    simp [project,same] at eq
  have strict := Fintype.card_lt_of_injective_not_surjective project injective notOnto
  rw [Fintype.card_sigma,Fintype.card_sum,Fintype.card_coe] at strict
  exact strict

theorem bill {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+14≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (D : Plan) (valid : Valid D)
    (free : ∀ e∈D.need,e∉Odd37SixDetourMissing.missing G Q) (detour : ¬OutsideExtension P Q)
    (noRepeat : ∀ side, AtWindow D side → ∀ i j : Fin 4, i<j → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex (pick D side i)) z.val.val → G.Adj (Q.vertex (pick D side j)) z.val.val →
      G.Adj (Q.vertex (pick D side i)) w.val.val → G.Adj (Q.vertex (pick D side j)) w.val.val → z=w) :
    2*(p+22)≤(∑ i : Fin 7,contacts P (Q.vertex i))+contacts P (Q.vertex D.overlap)+
      (∑ i : Fin 7,contacts Q (Q.vertex i))+contacts Q (Q.vertex D.overlap)+
      (residue D false).card+(residue D true).card := by
  classical
  let u (i : Fin 7) := contacts P (Q.vertex i)
  let v (i : Fin 7) := contacts Q (Q.vertex i)
  let Z := Exterior P Q apart
  have order := split_order G P Q apart
  change Fintype.card V=p+8+Fintype.card Z at order
  have charge (side : Bool) :
      p+22≤fourSum (fun i=>u (pick D side i))+fourSum (fun i=>v (pick D side i))+
        (residue D side).card := by
    let W (i : Fin 4) : Outside P := ⟨Q.vertex (pick D side i),fun j=>apart j (pick D side i)⟩
    have counted := score G P Q apart D side valid free detour (noRepeat side) |>.1
    rw [sum_four] at counted
    let count (i : Fin 4) := Fintype.card {z : Z // G.Adj (W i).val z.val.val}
    change fourSum count≤Fintype.card Z+(residue D side).card at counted
    have rows : fourSum (fun i=>outsideContacts (liftOutside P Q apart) (W i))=fourSum count := by
      unfold fourSum
      dsimp only
      rw [exterior_rows G P Q apart W 0,exterior_rows G P Q apart W 1,
        exterior_rows G P Q apart W 2,exterior_rows G P Q apart W 3]
    have total := four_split G minimum P Q apart W
    rw [rows] at total
    change 4*δ≤fourSum (fun i=>u (pick D side i))+fourSum (fun i=>v (pick D side i))+fourSum count at total
    omega
  have combine (f : Fin 7→Nat) :
      fourSum (fun i=>f (pick D false i))+fourSum (fun i=>f (pick D true i))=
        (∑ i : Fin 7,f i)+f D.overlap := by
    rw [←sum_four,←sum_four]
    change (∑ i : Fin 4,f (D.left i))+(∑ i : Fin 4,f (D.right i))=_
    have x := Finset.sum_image (s:=Finset.univ) (g:=D.left)
      (f:=f) (valid.1 false).injective.injOn
    have y := Finset.sum_image (s:=Finset.univ) (g:=D.right)
      (f:=f) (valid.1 true).injective.injOn
    rw [←x,←y]
    have together := Finset.sum_union_inter (s₁:=Finset.univ.image D.left)
      (s₂:=Finset.univ.image D.right) (f:=f)
    rw [valid.2.1,valid.2.2.1,Finset.sum_singleton] at together
    exact together.symm
  have left := charge false
  have right := charge true
  have sumU := combine u
  have sumV := combine v
  change 2*(p+22)≤(∑ i : Fin 7,u i)+u D.overlap+
    (∑ i : Fin 7,v i)+v D.overlap+(residue D false).card+(residue D true).card
  omega

#print axioms bill
end Erdos556External.Odd36SixDetourScore
