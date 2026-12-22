module
import all C36ThreeFanData
import all CroppedUnorderedGapBudget

namespace Erdos556External.C34ThreeFanExecute
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd34FanPhysical Odd35LocalRoute Odd31ThreeFanData
open Odd29ContactRoutes Odd29Q3Budget Odd29Q3ContactData C36ThreeFanData
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem exclude {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (five : 5≤surplus) (stock : 30≤δ+surplus) (long : 14≤p)
    (wide : 16≤p ∨ 6≤surplus)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c)
    (E : Edges)
    (geometry : ∀ i j,link E i j ↔ G.Adj (labels b c i) (labels b c j))
    (result : C36ThreeFanData.Result E) : False := by
  classical
  let q := 3
  let label := labels b c
  have knownEdges (i j : Tag) (hit : link E i j) : G.Adj (label i) (label j) := (geometry i j).1 hit
  have blocked (i j : Tag) (hit : G.Adj (label i) (label j)) : link E i j := (geometry i j).2 hit
  have once := labels_inj b c different
  have avoided := away b c
  have first := label_first b c
  have last := label_last b c
  rcases result with ⟨route,certified⟩|⟨W,shape,strong⟩
  · exact detour (Odd35LocalRoute.extend G P Q label once avoided 0 (Fin.ofNat _ q)
      first last route (link E) certified knownEdges)
  obtain ⟨rowNodup,subset,walk,shares,numerical⟩ := shape
  let k := W.rows.length
  let row (i : Fin k) : Outside P := ⟨label (W.atRow i),fun j=>avoided j _⟩
  have rowIdentity : Function.Injective W.atRow := by
    intro a d eq
    apply Fin.ext
    exact rowNodup.eq_of_getElem_eq a.isLt d.isLt eq
  have rowMem (i : Fin k) : W.atRow i∈W.rows := List.get_mem W.rows i
  have shared (i j : Fin k) (differentRows : i≠j) (z : Exterior P Q apart) (zb : z≠b) (zc : z≠c)
      (left : G.Adj (row i).val z.val.val) (right : G.Adj (row j).val z.val.val) : False := by
    let withZ (x : Option (Label q)) : V := x.elim z.val.val label
    have avoidsZ (x : Label q) : label x≠z.val.val := by
      refine Fin.addCases (m:=q+1) (n:=2) ?_ ?_ x
      · intro a different
        apply z.property a
        apply Subtype.ext
        change Q.vertex a=z.val.val
        simpa [label,labels] using different
      intro a same
      have physical : label (Fin.natAdd 4 a)=(extras b c a).val.val :=
        Fin.append_right _ _ _
      change label (Fin.natAdd 4 a)=z.val.val at same
      rw [physical] at same
      have options : a=0 ∨ a=1 := by omega
      rcases options with rfl|rfl
      · exact zb (Subtype.ext (Subtype.ext (by simpa [extras] using same.symm)))
      exact zc (Subtype.ext (Subtype.ext (by simpa [extras] using same.symm)))
    have named : Function.Injective withZ := by
      intro a d equal
      cases a with
      | none =>
        cases d with
        | none => rfl
        | some d => exact (avoidsZ d equal.symm).elim
      | some a =>
        cases d with
        | none => exact (avoidsZ a equal).elim
        | some d => exact congrArg some (once equal)
    have safe (a : Fin (p+1)) (x : Option (Label q)) : P.vertex a≠withZ x := by
      cases x with
      | none => exact z.val.property a
      | some x => exact avoided a x
    have route := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp shares _ (rowMem i)) _ (rowMem j))
      (fun hit=>differentRows (rowIdentity hit))
    apply detour
    refine Odd35LocalRoute.extend G P Q withZ named safe (some 0) (some (Fin.ofNat _ q)) first last
      (W.openAt (W.atRow i) (W.atRow j)) (withOne E (W.atRow i) (W.atRow j)) route ?_
    intro x y edge
    cases x with
    | none =>
      cases y with
      | none => exact edge.elim
      | some y =>
        rcases edge with rfl|rfl
        · exact left.symm
        exact right.symm
    | some x =>
      cases y with
      | none =>
        rcases edge with rfl|rfl
        · exact left
        exact right
      | some y => exact knownEdges x y edge
  let n := W.carrier.length-1
  have inside (i : Fin k) : W.atRow i∈W.carrier :=
    List.contains_iff_mem.mp (List.all_eq_true.mp subset _ (rowMem i))
  have size : W.carrier.length=n+1 := by
    have positive : 0<W.carrier.length := by
      have big : 0<W.rows.length := by rcases numerical with ⟨h,_⟩|⟨h,_⟩ <;> omega
      have t := inside ⟨0,big⟩
      obtain ⟨i, _⟩ := List.mem_iff_get.mp t
      exact Nat.zero_lt_of_lt i.isLt
    dsimp [n]
    omega
  obtain ⟨T,carrierTags⟩ := carrier G label once 0 W.carrier
    (link E) walk knownEdges n size
  have atCarrier (i : Fin k) : ∃ j : Fin (n+1),T.vertex j=(row i).val := by
    obtain ⟨j,tag⟩ := List.mem_iff_get.mp (inside i)
    let x : Fin (n+1) := ⟨j.val,by have := j.isLt;omega⟩
    refine ⟨x,?_⟩
    rw [carrierTags]
    change label (atIndex 0 W.carrier j.val)=label (W.atRow i)
    apply congrArg label
    simpa only [atIndex,getElem?_pos W.carrier j.val j.isLt,Option.getD_some,List.get_eq_getElem] using tag
  choose embedding positions using atCarrier
  have injective : Function.Injective embedding := by
    intro i j eq
    apply rowIdentity
    apply once
    exact (positions i).symm.trans ((congrArg T.vertex eq).trans (positions j))
  have disjointT (i : Fin (p+1)) (j : Fin (n+1)) : P.vertex i≠T.vertex j := by
    rw [carrierTags]
    exact avoided i _
  have payP := CroppedUnorderedGapBudget.selected_injective G P T disjointT standard embedding injective
  simp only [positions] at payP
  have charge := Odd35LocalAccounting.charge G minimum P Q apart row b c different shared
  have order := split_order G P Q apart
  change Fintype.card V=p+q+2+Fintype.card (Exterior P Q apart) at order
  rcases numerical with ⟨length,carrierBound⟩|⟨length,enough⟩
  · have paid : (∑ i : Fin k,contacts P (row i).val)≤p+n+1 :=
      (Nat.le_add_right _ _).trans payP
    have each (i : Fin k) : contacts Q (row i).val≤q+1 := by
      exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin _)
    have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>each i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at sum
    have eB := Fintype.card_le_of_injective (f:=(Subtype.val : {i : Fin k // G.Adj (row i).val b.val.val}→Fin k))
      Subtype.val_injective
    have eC := Fintype.card_le_of_injective (f:=(Subtype.val : {i : Fin k // G.Adj (row i).val c.val.val}→Fin k))
      Subtype.val_injective
    rw [Fintype.card_fin] at eB eC
    have len : k=5 := length
    have full := congrArg (fun a : Nat=>a*δ) len
    have sumWidth := congrArg (fun a : Nat=>a*(q+1)) len
    have occupied : 5 ≤ n+1 := by
      have space := Fintype.card_le_of_injective embedding injective
      rw [Fintype.card_fin,Fintype.card_fin,len] at space
      exact space
    have saving : 3 ≤ (p+n+1)/(k+1) := by rw [len];omega
    have cost : (∑ i : Fin k,contacts P (row i).val)+3≤p+n+1 := by omega
    have bound : n+1≤9 := by dsimp [n];omega
    omega
  have countQ (i : Fin k) : contacts Q (row i).val ≤
      Fintype.card {j : Core q // link E (W.atRow i) (Fin.castAdd 2 j)} := by
    let embed (j : {j : Core q // G.Adj (row i).val (Q.vertex j)}) :
        {j : Core q // link E (W.atRow i) (Fin.castAdd 2 j)} :=
      ⟨j.val,blocked _ _ (by simpa only [row,label,labels,Fin.append_left] using j.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>countQ i)
  change _≤costQ E W at sumQ
  have countExt (j : Fin 2) :
      Fintype.card {i : Fin k // G.Adj (row i).val (extras b c j).val.val}≤costExterior E W j := by
    let embed (i : {i : Fin k // G.Adj (row i).val (extras b c j).val.val}) :
        {i : Fin k // link E (W.atRow i) (extTag q j)} :=
      ⟨i.val,blocked _ _ (by
        change G.Adj (row i.val).val (label (Fin.natAdd 4 j))
        have physical : label (Fin.natAdd 4 j)=(extras b c j).val.val :=
          Fin.append_right _ _ _
        rw [physical]
        exact i.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have useB := countExt 0
  have useC := countExt 1
  change Fintype.card {i : Fin k // G.Adj (row i).val b.val.val}≤_ at useB
  change Fintype.card {i : Fin k // G.Adj (row i).val c.val.val}≤_ at useC
  have full := congrArg (fun a : Nat=>a*δ) (show k=4 from length)
  have four : k=4 := length
  have savings : 3≤(p+n+1)/(k+1) := by rw [four];omega
  have regular (cheap : W.carrier.length+charged E W≤15) : False := by
    unfold charged at cheap
    have fourInCarrier : 4≤n+1 := by
      simpa only [four,Fintype.card_fin] using Fintype.card_le_of_injective embedding injective
    have better (enough : 16≤p) : 4≤(p+n+1)/(k+1) := by rw [four];omega
    rcases wide with large|marginSix
    · have save := better large
      omega
    omega
  have bounded (S : Roads 6) (w quota : Nat) (positive : 0<w)
      (index : ∀ j : Fin 4, W.atRow (Fin.cast four.symm j)=S.rows j)
      (haveEdges : ∀ i j,adjacency S.edges i j → link E i j)
      (valid : S.Valid w) (small : Odd29ContactBlocks.canChoose S.conflict (quota+1) (Odd29ContactBlocks.labels w)=false) :
      (∑ i : Fin k,contacts P (row i).val) ≤ quota*((p+w)/w) := by
    have localBound (start : Nat) : (Odd29BlockPartition.block G P (label ∘ S.rows) start w).card≤quota :=
      Odd29BlockPartition.local_bound G P S label once avoided
        (fun i j hit=>knownEdges i j (haveEdges i j hit)) standard valid small start
    have enough : p+1 ≤ w*((p+w)/w) := by
      have r := Nat.mod_lt (p+w) positive
      have eq := Nat.mod_add_div (p+w) w
      omega
    have sumBound := Odd29Q3Budget.fan_with_gap G P (label ∘ S.rows) positive localBound enough
    have rowEq (i : Fin 4) : (row (Fin.cast four.symm i)).val = label (S.rows i) := congrArg label (index i)
    have changeIndex := Equiv.sum_comp (finCongr four.symm) (fun i : Fin k=>contacts P (row i).val)
    simp only [finCongr_apply,rowEq] at changeIndex
    rw [←changeIndex]
    dsimp only [Function.comp_def] at sumBound
    omega
  rcases strong length with cheap|left|middle|right
  · exact regular cheap
  · have low := bounded fan02 5 4 (by decide) (by intro j; fin_cases j <;> simp [Cover.atRow,left.1,fan02])
      left.2.2 fan02_valid5 fan02_bound5
    have total := left.2.1
    unfold charged at total
    rcases wide with large|marginSix <;> omega
  · have low := bounded C36Fan03Data.roads 7 5 (by decide)
      (by intro j; fin_cases j <;> simp [Cover.atRow,middle.1,C36Fan03Data.roads])
      middle.2.2 C36Fan03Data.valid C36Fan03Data.bound
    have total := middle.2.1
    unfold charged at total
    omega
  · have low := bounded fan13 5 4 (by decide) (by intro j; fin_cases j <;> simp [Cover.atRow,right.1,fan13])
      right.2.2 fan13_valid5 fan13_bound5
    have total := right.2.1
    unfold charged at total
    rcases wide with large|marginSix <;> omega

#print axioms exclude
end Erdos556External.C34ThreeFanExecute
