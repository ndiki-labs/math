module
import all Odd29FanData
import all Odd34FanPhysical

namespace Erdos556External.Odd29FanPaired
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd34FanPhysical Odd35LocalRoute Odd29FanData
open scoped Classical BigOperators
set_option autoImplicit false
universe u

def Valid {q : Nat} (S : Bounds q) (W : Cover q) (x y : Label q) : Prop :=
  W.rows.Nodup ∧ W.rows.length=4 ∧
  (W.rows.all (fun i=>W.rows.all (fun j=>decide (i≠j →
    Detour (q:=q) (some (0:Label q)) (some (Fin.ofNat _ q)) (W.openAt i j) (addPair S i j))))=true) ∧
  ((W.absent.all fun record=>decide
      (Detour (q:=q) 0 (Fin.ofNat _ q) record.2
        (fun a b=>S.known a b=true ∨ sameEdge a b record.1.1 record.1.2=true)))=true) ∧
  S.known (atIndex 0 W.rows 0) x=true ∧ S.known (atIndex 0 W.rows 1) x=true ∧
  S.known (atIndex 0 W.rows 2) y=true ∧ S.known (atIndex 0 W.rows 3) y=true ∧
  capQ S W+capExt S W 0+capExt S W 1≤q+7

instance {q : Nat} (S : Bounds q) (W : Cover q) (x y : Label q) : Decidable (Valid S W x y) := by
  unfold Valid
  infer_instance

theorem exclude {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+9≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c)
    (S : Bounds q)
    (knownEdges : ∀ i j,S.known i j=true → G.Adj (labels b c i) (labels b c j))
    (upperEdges : ∀ i j,G.Adj (labels b c i) (labels b c j) → S.upper i j=true)
    (W : Cover q) (x y : Label q) (valid : Valid S W x y) : False := by
  classical
  let label := labels b c
  have once := labels_inj b c different
  have avoided := away b c
  have first := label_first b c
  have last := label_last b c
  obtain ⟨rowNodup,length,shares,absent,firstX,secondX,firstY,secondY,enough⟩ := valid
  have blocked (i j : Label q) (hit : G.Adj (label i) (label j)) :
      countAt S W i j=true := by
    unfold countAt
    apply Bool.and_eq_true_iff.mpr
    refine ⟨upperEdges i j hit,?_⟩
    rw [Bool.not_eq_true']
    apply Bool.eq_false_of_not_eq_true
    intro member
    obtain ⟨⟨⟨a,d⟩,order⟩,inList,used⟩ := List.any_eq_true.mp member
    have reach : G.Adj (label a) (label d) := by
      rcases (of_decide_eq_true used) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hit
      exact hit.symm
    have correct := of_decide_eq_true (List.all_eq_true.mp absent _ inList)
    apply detour
    refine Odd35LocalRoute.extend G P Q label once avoided 0 (Fin.ofNat _ q)
      first last order _ correct (fun x y willing=>?_ )
    rcases willing with regular|extra
    · exact knownEdges _ _ regular
    rcases (of_decide_eq_true extra) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact reach
    exact reach.symm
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
      have options : a=0 ∨ a=1 := by omega
      rcases options with rfl|rfl
      · exact zb (Subtype.ext (Subtype.ext (by simpa [label,labels,extras] using same.symm)))
      exact zc (Subtype.ext (Subtype.ext (by simpa [label,labels,extras] using same.symm)))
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
      (W.openAt (W.atRow i) (W.atRow j)) (Odd29FanData.addPair S (W.atRow i) (W.atRow j)) route ?_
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
  let ix : Fin 4 ≃ Fin k := finCongr length.symm
  have step (i j : Fin k) (ne : i≠j) (a : Label q)
      (left : S.known (W.atRow i) a=true) (right : S.known (W.atRow j) a=true) :
      2*(contacts P (row i).val+contacts P (row j).val)<p+6 := by
    by_contra! enough
    apply standard
    exact CommonNeighborExtension.extend_through_common (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P (row i).val (row j).val (label a) (fun eq=>ne (rowIdentity (once eq)))
      (row i).property (row j).property (fun n=>avoided n a)
      (knownEdges _ _ left) (knownEdges _ _ right).symm enough
  have tag (i : Fin 4) : W.atRow (ix i)=atIndex 0 W.rows i.val := by
    have within : i.val<W.rows.length := by rw [length]; exact i.isLt
    simp only [atIndex,getElem?_pos W.rows i.val within,Option.getD_some]
    rfl
  have pFirst : 2*(contacts P (row (ix 0)).val+contacts P (row (ix 1)).val)<p+6 := by
    apply step _ _ (fun eq=>(by decide : (0:Fin 4)≠1) (ix.injective eq)) x
    · rw [tag]; exact firstX
    rw [tag]; exact secondX
  have pSecond : 2*(contacts P (row (ix 2)).val+contacts P (row (ix 3)).val)<p+6 := by
    apply step _ _ (fun eq=>(by decide : (2:Fin 4)≠3) (ix.injective eq)) y
    · rw [tag]; exact firstY
    rw [tag]; exact secondY
  have payP : (∑ i : Fin k,contacts P (row i).val)≤p+5 := by
    have four : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide +kernel
    rw [←Equiv.sum_comp ix (fun i=>contacts P (row i).val),four]
    simp only [Finset.sum_insert,Finset.sum_singleton,show (0 : Fin 4)∉({1,2,3} : Finset _) from by decide,
      show (1 : Fin 4)∉({2,3} : Finset _) from by decide,
      show (2 : Fin 4)∉({3} : Finset _) from by decide,not_false_eq_true]
    omega
  have charge := Odd35LocalAccounting.charge G minimum P Q apart row b c different shared
  have order := split_order G P Q apart
  change Fintype.card V=p+q+2+Fintype.card (Exterior P Q apart) at order
  have countQ (i : Fin k) : contacts Q (row i).val ≤
      Fintype.card {j : Core q // countAt S W (W.atRow i) (Fin.castAdd 2 j)=true} := by
    let embed (j : {j : Core q // G.Adj (row i).val (Q.vertex j)}) :
        {j : Core q // countAt S W (W.atRow i) (Fin.castAdd 2 j)=true} :=
      ⟨j.val,blocked _ _ (by simpa only [row,label,labels,Fin.append_left] using j.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>countQ i)
  change _≤capQ S W at sumQ
  have countExt (j : Fin 2) :
      Fintype.card {i : Fin k // G.Adj (row i).val (extras b c j).val.val}≤capExt S W j := by
    let embed (i : {i : Fin k // G.Adj (row i).val (extras b c j).val.val}) :
        {i : Fin k // countAt S W (W.atRow i) (extTag q j)=true} :=
      ⟨i.val,blocked _ _ (by simpa only [row,label,labels,extTag,Fin.append_right] using i.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have useB := countExt 0
  have useC := countExt 1
  change Fintype.card {i : Fin k // G.Adj (row i).val b.val.val}≤_ at useB
  change Fintype.card {i : Fin k // G.Adj (row i).val c.val.val}≤_ at useC
  have full := congrArg (fun a : Nat=>a*δ) (show k=4 from length)
  omega

#print axioms exclude
end Erdos556External.Odd29FanPaired
