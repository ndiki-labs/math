module
public meta import Lean.PrivateName
import all C13CliqueSevenLongInside

/-! Christian Hissibini, private. The possible order-49 case of the
ledger uses deficits of the real bipartition of the thirty exterior vertices. -/
namespace Erdos556External.C13CliqueSevenHardBipartite

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSevenNearLedger C13CliqueSevenLongInside
open C13CliqueSevenPathContacts (ends)
open C13BipartiteDefects C13CliqueSevenLongNumbers
open C12ShortCircumference (relation edge_count)
open C13PartitionEdgeLedger (directed symmetric)
open C13CliqueTenRowLedger (row directed_rows)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {f : Fin 7 ↪ Fin n}

macro "splitHardBip%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))

private theorem rectangle {k : Nat} (F : Graph k) (p : Fin k→Bool)
    (proper : ∀ i j,(relation F).Adj i j→p i≠p j) (c : Bool) (X Y : Finset (Fin k))
    (subX : X⊆side p c) (subY : Y⊆side p (!c)) :
    X.card*Y.card≤C13CliqueSevenBipartiteSixPath.deficit (relation F) p c + directed F X Y := by
  classical
  have pay (x : Fin k) (hx : x∈X) :
      Y.card≤(defects (relation F) p c x).card + (row F Y x).card := by
    have split := Finset.card_filter_add_card_filter_not (s:=Y) (fun y=>F.adj x y=true)
    have included : (Y.filter (fun y=>¬F.adj x y=true))⊆defects (relation F) p c x :=
      fun y hy=>defects_spec.mpr ⟨subY (Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2⟩
    have cap := Finset.card_le_card included
    change (row F Y x).card+_=_ at split
    omega
  have bills := Finset.sum_le_sum (s:=X) pay
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.sum_add_distrib,←directed_rows] at bills
  have more := Finset.sum_le_sum_of_subset (f:=fun x=>(defects (relation F) p c x).card) subX
  have all := oriented (relation F) p proper c
  unfold C13CliqueSevenBipartiteSixPath.deficit
  rw [edge_count] at all ⊢
  omega

theorem paid (M : Shortest G f 5) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (off : ∀ z∈W,z∉Set.range M.route.path.vertex)
    (thirty : W.card=30) (few : (marked G f W).card≤7) (avoid : ¬G.ContainsCycle 13)
    (tight : critical 49 30 (marked G f W).card (ends M) (nearSet M W).card) :
    base 49 30 (marked G f W).card (ends M) (nearSet M W).card+G.edgeCountIn W.toList+
      min ((marked G f W).card+ends M) 5 < C13OddRimBudget.manuscriptFloor 49 := by
  classical
  let tag : Fin W.card ↪ Fin n :=
    ⟨fun i=>(W.equivFin.symm i).val,fun _ _ eq=>W.equivFin.symm.injective (Subtype.ext eq)⟩
  have tagMem (i : Fin W.card) : tag i∈W := (W.equivFin.symm i).property
  let F := G.induced tag tag.injective
  let H := marked G f W
  let Z := nearSet M W
  let U := removed M W
  let lift (S : Finset (Fin n)) : Finset (Fin W.card) := Finset.univ.filter (fun i=>tag i∈S)
  have pulled (S : Finset (Fin n)) (sub : S⊆W) : (lift S).map tag=S := by
    ext x
    simp only [lift,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact hi
    intro hx
    let ix := W.equivFin ⟨x,sub hx⟩
    have val : tag ix=x := congrArg Subtype.val (W.equivFin.symm_apply_apply ⟨x,sub hx⟩)
    exact ⟨ix,val.symm ▸ hx,val⟩
  have count (S : Finset (Fin n)) (sub : S⊆W) : (lift S).card=S.card := by
    exact (Finset.card_map tag).symm.trans (congrArg Finset.card (pulled S sub))
  have graphCount (S : Finset (Fin n)) (sub : S⊆W) :
      F.edgeCountIn (lift S).toList=G.edgeCountIn S.toList := by
    have eq := G.edgeCountIn_induced tag tag.injective (lift S).toList
    have perm : ((lift S).toList.map tag).Perm S.toList := by
      apply (List.perm_ext_iff_of_nodup ((lift S).nodup_toList.map tag.injective) S.nodup_toList).mpr
      intro x
      simp only [List.mem_map,Finset.mem_toList]
      exact Finset.mem_map.symm.trans (by rw [pulled S sub])
    exact eq.trans (G.edgeCountIn_perm perm)
  have all : lift W=Finset.univ := by ext i; simp [lift,tagMem]
  have money := graphCount W (Finset.Subset.refl W)
  rw [all] at money
  have correctOrder : (Finset.univ : Finset (Fin W.card)).toList.Perm (List.finRange W.card) :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp)
  rw [F.edgeCountIn_perm correctOrder,Graph.edgeCountIn_finRange] at money
  have hSub : H⊆W := Finset.filter_subset _ _
  have zSub := near_subset M W
  have uSub := removed_subset M W
  have hn : H.card≤W.card:=Finset.card_le_card hSub
  have sizes : Z.card+H.card≤W.card := by
    have eq := Finset.card_union_of_disjoint (near_disjoint M long W out off)
    have fit : (H∪Z).card≤W.card := Finset.card_le_card (Finset.union_subset hSub zSub)
    change (H∪Z).card=H.card+Z.card at eq
    omega
  have enough : Z.card≤30-H.card := by omega
  have endsTwo := both_empty M long W out off
  have jBound := C13CliqueSevenPathContacts.end_count M
  by_cases bip : (relation F).Bipartite
  · obtain ⟨p,proper⟩ := bip
    let X := lift H∩side p true
    let Y := lift H∩side p false
    let S := lift Z∩side p true
    let T := lift Z∩side p false
    have shore (P : Finset (Fin W.card)) :
        Disjoint (P∩side p true) (P∩side p false) ∧
          (P∩side p true)∪(P∩side p false)=P := by
      constructor
      · apply Finset.disjoint_left.mpr
        intro i hi hj
        have a := (member p true i).mp (Finset.mem_inter.mp hi).2
        have b := (member p false i).mp (Finset.mem_inter.mp hj).2
        simp [a] at b
      ext i
      simp only [Finset.mem_union,Finset.mem_inter,member]
      cases p i <;> simp
    have hNum := Finset.card_union_of_disjoint (shore (lift H)).1
    rw [(shore (lift H)).2,count H hSub] at hNum
    change H.card=X.card+Y.card at hNum
    have zNum := Finset.card_union_of_disjoint (shore (lift Z)).1
    rw [(shore (lift Z)).2,count Z zSub] at zNum
    change Z.card=S.card+T.card at zNum
    have shoreNum := size_sum p true
    change (side p true).card+(side p false).card=W.card at shoreNum
    have included (c : Bool) : (lift H∩side p c)⊆side p c := Finset.inter_subset_right
    have hFit (c : Bool) :
        (lift Z∩side p c).card+(lift H∩side p c).card≤(side p c).card := by
      have dis : Disjoint (lift Z∩side p c) (lift H∩side p c) := by
        apply Finset.disjoint_left.mpr
        intro i iz ih
        exact Finset.disjoint_left.mp (near_disjoint M long W out off)
          (Finset.mem_filter.mp (Finset.mem_inter.mp ih).1).2
          (Finset.mem_filter.mp (Finset.mem_inter.mp iz).1).2
      exact (Finset.card_union_of_disjoint dis).symm ▸
        Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have noSix (c : Bool) : ∀ x∈lift H∩side p c,∀ y∈lift H∩side p c,x≠y→
        ¬Nonempty ((relation F).SimplePath 6 x y) := by
      rintro x hx y hy _ ⟨P⟩
      have hx' := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
      have hy' := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2
      let Q : (relation G).SimplePath 6 (tag x) (tag y) :=
        ⟨tag∘P.vertex,tag.injective.comp P.injective,congrArg tag P.first,
          congrArg tag P.last,fun i=>P.consecutive i⟩
      exact no_marked_path M long out (by decide) (by decide) hx' hy' ⟨⟨Q,fun i=>tagMem (P.vertex i)⟩⟩
    have lCap := C13CliqueSevenBipartiteSixPath.marked_cap (relation F) p proper true X (included true) (noSix true)
    have rCap := C13CliqueSevenBipartiteSixPath.marked_cap (relation F) p proper false Y (included false) (noSix false)
    let D := C13CliqueSevenBipartiteSixPath.deficit (relation F) p true
    have flip : C13CliqueSevenBipartiteSixPath.deficit (relation F) p false=D := by
      unfold D C13CliqueSevenBipartiteSixPath.deficit
      change (side p false).card*(side p true).card-(relation F).edgeCount=_
      rw [Nat.mul_comm]
      rfl
    change X.card≤sideCap (side p true).card (side p false).card D at lCap
    change Y.card≤sideCap (side p false).card (side p true).card
      (C13CliqueSevenBipartiteSixPath.deficit (relation F) p false) at rCap
    rw [flip] at rCap
    have budget := oriented (relation F) p proper true
    have bill : G.edgeCountIn W.toList+D=(side p true).card*(side p false).card := by
      unfold D C13CliqueSevenBipartiteSixPath.deficit
      rw [edge_count] at budget ⊢
      change F.edgeCount+_=(side p true).card*(side p false).card at budget
      change _+((side p true).card*(side p false).card-F.edgeCount)=_
      omega
    have one := rectangle F p proper true S T Finset.inter_subset_right Finset.inter_subset_right
    have decomp := (splitHardBip%) F S T (shore (lift Z)).1
    change F.edgeCountIn (S∪T).toList=_ at decomp
    rw [show S∪T=lift Z from (shore (lift Z)).2,graphCount Z zSub] at decomp
    have nearPaid : G.edgeCountIn Z.toList≤min 2 (Z.card/2) := edges_inside M long W out off
    have nearDebt : S.card*T.card≤D+min 2 (Z.card/2) := by change _≤D+_ at one;omega
    have eDebt (c : Bool) :
        let A := lift Z∩side p c
        let B := lift H∩side p (!c)
        A.card*B.card≤D+C13CliqueSevenLongNumbers.exceptions (ends M) Z.card*B.card := by
      intro A B
      let L := A∩lift U
      have ASub : A⊆lift Z := Finset.inter_subset_left
      have LSide : L⊆side p c := Finset.inter_subset_left.trans Finset.inter_subset_right
      have BSide : B⊆side p (!c) := Finset.inter_subset_right
      have noAdj (x : Fin W.card) (hx : x∈L) (y : Fin W.card) (hy : y∈B) :
          ¬(relation F).Adj x y := by
        have inU := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
        have inH := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2
        have hyW := (Finset.mem_filter.mp inH).1
        exact removed_no_marked_contact M long W out off inU hyW (Finset.mem_filter.mp inH).2
      have width := rectangle_debt (relation F) p proper c L B LSide BSide noAdj
      have dBound : L.card*B.card≤D := by
        have same : C13CliqueSevenBipartiteSixPath.deficit (relation F) p c=D := by
          cases c
          · exact flip
          rfl
        rw [←same]
        unfold C13CliqueSevenBipartiteSixPath.deficit
        omega
      have part : A.card≤L.card+(lift Z\lift U).card := by
        have decomp := (Finset.card_inter_add_card_sdiff A (lift U))
        have rest := Finset.card_le_card (s:=A\lift U) (t:=lift Z\lift U)
          (fun i hi=>let h:=Finset.mem_sdiff.mp hi;Finset.mem_sdiff.mpr ⟨ASub h.1,h.2⟩)
        change L.card+(A\lift U).card=A.card at decomp
        omega
      have sub : lift U⊆lift Z := fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,uSub (Finset.mem_filter.mp hi).2⟩
      have delta := Finset.card_sdiff_of_subset sub
      rw [count Z zSub,count U (uSub.trans zSub)] at delta
      have leave := count_removed M long W out off
      have parts : A.card≤L.card+C13CliqueSevenLongNumbers.exceptions (ends M) Z.card := by
        change Z.card≤U.card+C13CliqueSevenLongNumbers.exceptions (ends M) Z.card at leave
        omega
      have result := Nat.mul_le_mul_right B.card parts
      rw [Nat.add_mul] at result
      omega
    exact dense_bipartite few jBound enough endsTwo tight (by omega : (side p true).card+(side p false).card=30)
      (by omega : X.card+Y.card=H.card) (by omega : S.card+T.card=Z.card)
      (hFit true) (hFit false) bill lCap rCap nearDebt (eDebt true) (eDebt false)
  have avoidF : ¬F.ContainsCycle 13 := by
    rintro ⟨w,inj,edges⟩
    exact avoid ⟨tag∘w,tag.injective.comp inj,edges⟩
  have capF := C13CliqueSevenNonBipartite.paid F (by omega) (by omega) bip avoidF
  rw [money,thirty] at capF
  exact dense_nonbip few jBound enough endsTwo tight capF

#print axioms paid
end Erdos556External.C13CliqueSevenHardBipartite
