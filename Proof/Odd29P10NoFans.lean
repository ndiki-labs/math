module
import all Odd29P10Saturation
import all Odd29P10NoTouch
import all Odd36CrossCharge

namespace Erdos556External.Odd29P10NoFans
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open ThreeSegmentFan (Exterior)
open PathDoubleSweep (contacts)
open Odd29BlockPartition
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u

theorem impossible {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (high : 45≤δ) (margin : Fintype.card V+9≤4*δ)
    (P : Path G.Adj 11) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (outside : ¬OutsideExtension P Q)
    (absent : ¬Nonempty (FourRowNonconsecutive.Witnesses
      (fun r (z : Exterior P Q apart)=>G.Adj (Q.vertex r) z.val.val) 2))
    (heavy : 12≤fourSum (fun r=>contacts P (Q.vertex r)))
    (window : ∀ start,(block G P Q.vertex start 5).card≤4)
    (perm : Fin 4 ≃ Fin 4)
    (cycle : ∀ j,G.Adj (Q.vertex (perm j)) (Q.vertex (perm (j+1)))) : False := by
  classical
  let Z := Exterior P Q apart
  let row (r : Fin 4) (z : Z) := G.Adj (Q.vertex r) z.val.val
  let S (r : Fin 4) := (Finset.univ : Finset Z).filter (row r)
  let C := ((S 0∪S 1)∪S 2)∪S 3
  have hit {r : Fin 4} {z : Z} (h : z∈S r) : row r z := (Finset.mem_filter.mp h).2
  have overlap (i j : Fin 4) (gap : i.val+2≤j.val) : (S i∩S j).card≤1 := by
    by_contra! many
    let U := {z : Z // z∈S i∩S j}
    have eq : Fintype.card U=(S i∩S j).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
    obtain ⟨take⟩ : Nonempty (Fin 2 ↪ U) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,eq];omega)
    exact absent ⟨⟨i,j,gap,fun r=>(take r).val,fun _ _ same=>take.injective (Subtype.ext same),
      fun r=>hit (Finset.mem_inter.mp (take r).property).1,
      fun r=>hit (Finset.mem_inter.mp (take r).property).2⟩⟩
  let T := liftOutside P Q apart
  let A := firstRows T 0 (by decide : 0+3≤3)
  have index (i : Fin 4) : (A i).val=Q.vertex i := congrArg Q.vertex (Fin.ext (Nat.zero_add _))
  have nil (i j : Fin 4) (next : i.val+1=j.val) : (S i∩S j).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hz
    exact (consecutive_disjoint G P Q apart outside 0 (by decide) i j next z)
      ⟨by change G.Adj (A i).val z.val.val;rw [index];exact hit hi,
       by change G.Adj (A j).val z.val.val;rw [index];exact hit hj⟩
  have ci01 := nil 0 1 (by decide)
  have ci12 := nil 1 2 (by decide)
  have ci23 := nil 2 3 (by decide)
  have ci02 := overlap 0 2 (by decide)
  have ci03 := overlap 0 3 (by decide)
  have ci13 := overlap 1 3 (by decide)
  have ledger := (fanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
  change (S 0).card+(S 1).card+(S 2).card+(S 3).card≤C.card+(S 0∩S 1).card+(S 0∩S 2).card+
    (S 0∩S 3).card+(S 1∩S 2).card+(S 1∩S 3).card+(S 2∩S 3).card at ledger
  have countAt (r : Fin 4) : Fintype.card {z // row r z}=(S r).card :=
    (fanFact% Erdos556External.TwoPathExtension.filter_card) _
  have sumP : fourSum (fun r=>contacts P (Q.vertex r))≤12 := by
    let start (i : Fin 3) := 5*i.val
    have cover (i : Fin 11) : ∃ j : Fin 3,start j ≤ i.val ∧ i.val < start j+5 := by
      refine ⟨⟨i.val/5,by omega⟩,?_⟩
      dsimp [start]
      omega
    have paid := contact_sum G P Q.vertex start (fun _=>5) (fun _=>4) cover (fun j=>window (start j))
    have all : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
    simpa [all,fourSum,Nat.add_assoc] using paid
  have each (r : Fin 4) : contacts Q (Q.vertex r)≤3 :=
    contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q r
  have sumQ : fourSum (fun r=>contacts Q (Q.vertex r))≤12 := by
    have c0 := each 0
    have c1 := each 1
    have c2 := each 2
    have c3 := each 3
    unfold fourSum
    dsimp only
    omega
  have order : Fintype.card V=15+Fintype.card Z := split_order G P Q apart
  have counted := four_split G minimum P Q apart A
  have outsideCount (r : Fin 4) : outsideContacts T (A r)=(S r).card := by
    rw [exterior_rows G P Q apart A r,index r]
    exact countAt r
  unfold fourSum at counted sumP sumQ
  dsimp only at counted sumP sumQ
  rw [outsideCount 0,outsideCount 1,outsideCount 2,outsideCount 3,
    index 0,index 1,index 2,index 3] at counted
  have few : Fintype.card Z≤C.card+3 := by omega
  have anchor := Odd29P10Saturation.anchors G P Q heavy window
  let Far := (Finset.univ : Finset Z) \ C
  have cardFar : Far.card≤3 := by
    have eq : Far.card = Fintype.card Z-C.card := by
      dsimp [Far]
      rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ]
    omega
  let pSet := (Finset.univ : Finset (Fin 11)).image P.vertex
  let qSet := (Finset.univ : Finset (Fin 4)).image Q.vertex
  let zSet := Far.image (fun z=>z.val.val)
  let nbr := (Finset.univ : Finset V).filter (G.Adj (P.vertex 0))
  have cover : nbr⊆(pSet∪qSet)∪zSet := by
    intro v hv
    have edge := (Finset.mem_filter.mp hv).2
    by_cases pp : ∃ i,P.vertex i=v
    · obtain ⟨i,eq⟩ := pp
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩))
    by_cases qq : ∃ i,Q.vertex i=v
    · obtain ⟨i,eq⟩ := qq
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩))
    let z : Z := ⟨⟨v,fun i eq=>pp ⟨i,eq⟩⟩,fun i eq=>qq ⟨i,congrArg Subtype.val eq⟩⟩
    have away : z∉C := by
      intro mem
      change z∈((S 0∪S 1)∪S 2)∪S 3 at mem
      simp only [Finset.mem_union] at mem
      have hr : ∃ r,G.Adj (Q.vertex r) z.val.val := by
        rcases mem with ((a|b)|c)|d
        · exact ⟨0,hit a⟩
        · exact ⟨1,hit b⟩
        · exact ⟨2,hit c⟩
        exact ⟨3,hit d⟩
      exact Odd29P10NoTouch.no_touch G P Q apart standard perm cycle anchor z hr 0 edge
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨z,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,away⟩,rfl⟩)
  have pCap : pSet.card≤11 := (Finset.card_image_le).trans (by simp)
  have qCap : qSet.card≤4 := (Finset.card_image_le).trans (by simp)
  have zCap : zSet.card≤3 := (Finset.card_image_le).trans cardFar
  have degEq : degree G.Adj (P.vertex 0)=nbr.card :=
    (fanFact% Erdos556External.TwoPathExtension.filter_card) _
  have low := minimum (P.vertex 0)
  rw [degEq] at low
  have countedNbr := (Finset.card_le_card cover).trans
    ((Finset.card_union_le (pSet∪qSet) zSet).trans
      (Nat.add_le_add_right (Finset.card_union_le pSet qSet) _))
  omega

#print axioms impossible
end Erdos556External.Odd29P10NoFans
