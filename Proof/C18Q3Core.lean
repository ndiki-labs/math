module
public meta import Lean.PrivateName
import all C32DetachedRowCharge
import all Odd34FanPhysical
import all Erdos556External.Even47DetourIncidence
import all C22FourSparseData
import all C36ThreeFanData
import all Odd35StockSets
import all Odd31ThreeDetour10

namespace Erdos556External.C18Q3FanAcquire
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem recruit {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 12≤δ) (roof : p≤15)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (b c : Exterior P Q apart) :
    ∃ z : Exterior P Q apart,z≠b ∧ z≠c ∧
      (G.Adj (Q.vertex 0) z.val.val ∨ G.Adj (Q.vertex 3) z.val.val) := by
  classical
  by_contra! fails
  let Z := Exterior P Q apart
  let pick (i : Fin 2) : Fin 4 := if i=0 then 0 else 3
  have injective : Function.Injective pick := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [pick]
  have upper := CroppedUnorderedGapBudget.selected_injective G P Q apart standard pick injective
  have each (i : Fin 2) : δ≤ contacts P (Q.vertex (pick i))+5 := by
    let x : Outside P := ⟨Q.vertex (pick i),fun j=>apart j (pick i)⟩
    let N := (Finset.univ : Finset Z).filter (fun z=>G.Adj x.val z.val.val)
    have sub : N⊆({b,c}:Finset Z) := by
      intro z member
      have hit := (Finset.mem_filter.mp member).2
      by_cases hb : z=b
      · simp [hb]
      by_cases hc : z=c
      · simp [hc]
      have bad := fails z hb hc
      by_cases zero : i=0
      · exact False.elim (bad.1 (by simpa [x,pick,zero] using hit))
      exact False.elim (bad.2 (by simpa [x,pick,zero] using hit))
    have cardN : N.card≤2 := by
      have bound := Finset.card_insert_le b ({c}:Finset Z)
      rw [Finset.card_singleton] at bound
      exact (Finset.card_le_card sub).trans bound
    have qCap : contacts Q x.val≤3 :=
      contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q (pick i)
    have lower := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at lower
    have outside : Fintype.card {z : Z // G.Adj x.val z.val.val}=N.card := Fintype.card_subtype _
    rw [outside] at lower
    change δ≤contacts P x.val+5
    omega
  have a := each 0
  have d := each 1
  have two : (Finset.univ : Finset (Fin 2))={0,1} := by decide +kernel
  rw [two,Finset.sum_insert (by decide : (0 : Fin 2)∉({1} : Finset (Fin 2))),Finset.sum_singleton] at upper
  omega

#print axioms recruit
end Erdos556External.C18Q3FanAcquire


namespace Erdos556External.C18Q3FanData
open Odd35LocalRoute Odd31ThreeFanData Odd34FanData C36ThreeFanData
open C22FourSparseData (Rule)
open scoped BigOperators
set_option autoImplicit false

structure Model where
  edges : Edges
  neighbors : Finset (Fin 6)

def graph (M : Model) (i j : Fin 7) : Bool :=
  if hi : i.val < 6 then
    if hj : j.val < 6 then decide (link M.edges ⟨i.val,hi⟩ ⟨j.val,hj⟩)
    else decide ((⟨i.val,hi⟩ : Fin 6) ∈ M.neighbors)
  else if hj : j.val < 6 then decide ((⟨j.val,hj⟩ : Fin 6) ∈ M.neighbors)
  else false

def Verified (R : Rule) : Prop :=
  R.rows.length=5 ∧ R.rows.Nodup ∧
  (∀ i : Fin 4,(R.carrier.contains (R.atRow (i.castAdd 1)))=true) ∧
  Chain 0 R.carrier (fun i j=>R.allowed i j=true) ∧
  (∀ i j : Fin 5,i≠j → Detour (q:=3) (some (0:Fin 7)) (some 3)
    (R.route (R.atRow i) (R.atRow j)) (R.gain (R.atRow i) (R.atRow j)))

instance (R : Rule) : Decidable (Verified R) := by unfold Verified; infer_instance

def costQ (M : Model) (R : Rule) : Nat :=
  ∑ i : Fin 5,Fintype.card {j : Fin 4 // graph M (R.atRow i) (Fin.castAdd 3 j)=true}

def costTag (M : Model) (R : Rule) (j : Fin 3) : Nat :=
  Fintype.card {i : Fin 5 // graph M (R.atRow i) (Fin.natAdd 4 j)=true}

def shift (length : Nat) : Nat :=
  (([6, 6, 7, 8, 9, 10, 10, 11] : List Nat)[length % 8]?).getD 0

theorem shift_le (p length : Nat) (lo : 12≤p) (hi : p≤15) (small : length≤7) :
    length+(p+2)/2≤shift length+(p+length)/5 := by
  have audit : ∀ (p : Fin 16) (l : Fin 8), 12≤p.val →
      l.val+(p.val+2)/2≤shift l.val+(p.val+l.val)/5 := by decide +kernel
  exact audit ⟨p,by omega⟩ ⟨length,by omega⟩ lo

def Fits (M : Model) (R : Rule) : Prop :=
  (R.need.all fun e=>graph M e.1 e.2)=true ∧ R.carrier.length≤7 ∧
  shift R.carrier.length+costQ M R+(∑ j : Fin 3,costTag M R j)<25

instance (M : Model) (R : Rule) : Decidable (Fits M R) := by unfold Fits; infer_instance

def Direct (M : Model) (order : List (Fin 7)) : Prop :=
  Detour (q:=3) 0 3 order (fun i j=>graph M i j=true)

instance (M : Model) (order : List (Fin 7)) : Decidable (Direct M order) := by
  unfold Direct
  infer_instance

def Choice (E : Edges) : Prop :=
  (∃ order,Detour (q:=3) 0 3 order (link E)) ∨
  ∀ F : Finset (Fin 6),0∈F ∨ 3∈F →
    (∃ order,Direct ⟨E,F⟩ order) ∨ (∃ R,Verified R ∧ Fits ⟨E,F⟩ R)

def mixedEdges (mirror wing rim joined : Bool) : Edges :=
  [(0,1),(1,2),(2,3),(0,5),(3,5)] ++
    (if mirror then [(1,4),(3,4)] else [(0,4),(2,4)]) ++
    (if wing then (if mirror then [(1,3)] else [(0,2)]) else []) ++
    (if rim then [(0,3)] else []) ++ (if joined then [(4,5)] else [])

#print axioms shift_le
end Erdos556External.C18Q3FanData


namespace Erdos556External.C18Q3FanChoices
open Odd35LocalRoute Odd31ThreeFanData Odd34FanData C36ThreeFanData C18Q3FanData
open C22FourSparseData (Rule)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def directCatalog : List (List (Fin 7)) := [[0, 6, 1, 2, 3], [0, 1, 2, 6, 3], [0, 4, 6, 5, 3], [0, 6, 4, 1, 2, 3], [0, 2, 1, 6, 3], [0, 6, 4, 2, 3], [0, 6, 2, 1, 3], [0, 1, 4, 6, 3], [0, 6, 4, 5, 3], [0, 6, 5, 4, 3], [0, 1, 2, 4, 6, 3], [0, 1, 6, 5, 3], [0, 5, 6, 2, 3], [0, 5, 4, 6, 3], [0, 1, 2, 5, 6, 3], [0, 6, 5, 1, 2, 3], [0, 4, 5, 6, 3], [0, 4, 2, 1, 6, 3], [0, 4, 6, 2, 3], [0, 6, 5, 2, 3], [0, 1, 6, 4, 3], [0, 6, 2, 1, 4, 3], [0, 1, 5, 6, 3]]
private def paidCatalog : List Rule := [
  ⟨[(0,1), (0,4), (0,5), (0,6), (1,2), (2,3), (3,4), (3,5)],[1, 2, 4, 5, 6],[1, 2, 3, 4, 0, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 6, none, some 1, some 2, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 6, none, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3]), ((4,6),[some 0, some 6, none, some 4, some 3]), ((5,6),[some 0, some 6, none, some 5, some 3])]⟩,
  ⟨[(0,1), (0,4), (0,5), (1,2), (2,3), (3,4), (3,5), (3,6)],[1, 2, 4, 5, 6],[1, 2, 3, 4, 0, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 1, none, some 6, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 1, some 2, none, some 6, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3]), ((4,6),[some 0, some 4, none, some 6, some 3]), ((5,6),[some 0, some 5, none, some 6, some 3])]⟩,
  ⟨[(0,1), (0,6), (1,2), (1,4), (2,3), (3,4), (3,5)],[1, 2, 4, 5, 6],[2, 1, 4, 3, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 6, none, some 1, some 2, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 6, none, some 2, some 3]), ((4,5),[some 0, some 1, some 4, none, some 5, some 3]), ((4,6),[some 0, some 6, none, some 4, some 3]), ((5,6),[some 0, some 6, none, some 5, some 3])]⟩,
  ⟨[(0,1), (0,4), (0,5), (0,6), (1,2), (2,3), (2,4), (3,5)],[1, 2, 4, 5, 6],[1, 2, 4, 0, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 2, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 6, none, some 1, some 2, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 6, none, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3]), ((4,6),[some 0, some 6, none, some 4, some 2, some 3]), ((5,6),[some 0, some 6, none, some 5, some 3])]⟩,
  ⟨[(0,1), (0,4), (0,5), (1,2), (2,3), (2,4), (2,5)],[1, 2, 3, 4, 5],[1, 0, 4, 2, 3],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,3),[some 0, some 4, some 2, some 1, none, some 3]), ((1,4),[some 0, some 1, none, some 4, some 2, some 3]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3]), ((2,3),[some 0, some 1, some 2, none, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((2,5),[some 0, some 5, none, some 2, some 3]), ((3,4),[some 0, some 1, some 2, some 4, none, some 3]), ((3,5),[some 0, some 1, some 2, some 5, none, some 3]), ((4,5),[some 0, some 4, none, some 5, some 2, some 3])]⟩,
  ⟨[(0,1), (0,5), (1,2), (1,4), (2,3), (3,4), (3,5), (3,6)],[1, 2, 4, 5, 6],[2, 1, 4, 3, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 1, none, some 6, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 1, some 2, none, some 6, some 3]), ((4,5),[some 0, some 1, some 4, none, some 5, some 3]), ((4,6),[some 0, some 1, some 4, none, some 6, some 3]), ((5,6),[some 0, some 5, none, some 6, some 3])]⟩,
  ⟨[(0,1), (1,2), (1,4), (1,5), (2,3), (3,4), (3,5)],[0, 1, 2, 4, 5],[0, 1, 2, 3, 4],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,2),[some 0, none, some 2, some 1, some 4, some 3]), ((0,4),[some 0, none, some 4, some 1, some 2, some 3]), ((0,5),[some 0, none, some 5, some 1, some 2, some 3]), ((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((4,5),[some 0, some 1, some 4, none, some 5, some 3])]⟩,
  ⟨[(0,1), (0,4), (0,5), (1,2), (2,3), (2,4), (3,5), (3,6)],[1, 2, 4, 5, 6],[1, 2, 4, 0, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 2, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 1, none, some 6, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 1, some 2, none, some 6, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3]), ((4,6),[some 0, some 4, none, some 6, some 3]), ((5,6),[some 0, some 5, none, some 6, some 3])]⟩
]

private def found (M : Model) : Prop :=
  (∃ order∈directCatalog,Direct M order) ∨ (∃ R∈paidCatalog,Fits M R)

private instance (M : Model) : Decidable (found M) := by unfold found; infer_instance

private def checks (E : Edges) : Bool :=
  (List.finRange 7).all fun n=>
    (Odd35StockSets.enumerate n.val (List.finRange 6)).all fun row =>
      decide (0∈row.toFinset ∨ 3∈row.toFinset → found ⟨E,row.toFinset⟩)

private theorem verified : (paidCatalog.all fun R=>decide (Verified R))=true := by decide +kernel

private theorem ofChecked (E : Edges) (h : checks E=true) : Choice E := by
  right
  intro F hit
  have small := F.card_le_univ
  rw [Fintype.card_fin] at small
  obtain ⟨row,inEnum,eq⟩ := Odd35StockSets.covers F.card (List.finRange 6) F rfl
    (fun i _=>List.mem_finRange i)
  let n : Fin 7 := ⟨F.card,by omega⟩
  have valid := List.all_eq_true.mp h n (List.mem_finRange n)
  have matchRow := of_decide_eq_true (List.all_eq_true.mp valid row inEnum)
  rw [eq] at matchRow
  rcases matchRow hit with ⟨order,_,r⟩|⟨R,inCat,fit⟩
  · exact .inl ⟨order,r⟩
  exact .inr ⟨R,of_decide_eq_true (List.all_eq_true.mp verified R inCat),fit⟩

theorem choose (mode : Fin 3) (a b c d : Bool) : Choice (routeEdges mode a b c d) := by
  fin_cases mode <;> cases a <;> cases b <;> cases c <;> cases d
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩

theorem mixed (mirror a b d : Bool) : Choice (mixedEdges mirror a b d) := by
  cases mirror <;> cases a <;> cases b <;> cases d
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 2, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 2, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 2, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 2, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩

#print axioms choose
#print axioms mixed
end Erdos556External.C18Q3FanChoices


namespace Erdos556External.C18Q3FanExecute
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute Odd31ThreeFanData Odd34FanData Odd34FanPhysical C36ThreeFanData
open C18Q3FanData
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u

private def triple {α : Type u} (b c z : α) (i : Fin 3) : α :=
  if i=0 then b else if i=1 then c else z

private theorem triple_inj {α : Type u} (b c z : α) (bc : b≠c) (zb : z≠b) (zc : z≠c) :
    Function.Injective (triple b c z) := by
  intro i j same
  fin_cases i <;> fin_cases j <;> simp_all [triple]

theorem exclude {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 12≤δ) (credit : 17≤δ+surplus) (long : 12≤p) (roof : p≤15)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c)
    (E : Edges) (geometry : ∀ i j,link E i j ↔ G.Adj (labels b c i) (labels b c j))
    (catalog : Choice E) : False := by
  classical
  rcases catalog with ⟨L,route⟩|catalog
  · exact detour (Odd35LocalRoute.extend G P Q (labels b c) (labels_inj b c different)
      (away b c) 0 3 (label_first b c) (label_last b c) L (link E) route
        (fun i j=>(geometry i j).mp))
  obtain ⟨z,zb,zc,anchor⟩ := C18Q3FanAcquire.recruit G minimum stock roof P Q apart standard b c
  let F : Finset (Fin 6) := Finset.univ.filter (fun i=>G.Adj (labels b c i) z.val.val)
  have hits (i : Fin 6) : i∈F ↔ G.Adj (labels b c i) z.val.val := by simp [F]
  have hit : 0∈F ∨ 3∈F := by
    rw [hits,hits]
    exact anchor
  let M : Model := ⟨E,F⟩
  let tags := triple b c z
  have tagsInj := triple_inj b c z different zb zc
  let label : Fin 7→V := Fin.append Q.vertex (fun k : Fin 3=>(tags k).val.val)
  have first : label 0=Q.vertex 0 := rfl
  have last : label 3=Q.vertex 3 := rfl
  have extra : label 6=z.val.val := rfl
  have renamed (i : Fin 6) : label (Fin.castAdd 1 i)=labels b c i := by fin_cases i <;> rfl
  have fresh (i : Fin 6) : labels b c i≠z.val.val := by
    refine Fin.addCases (m:=4) (n:=2) ?_ ?_ i
    · intro j eq
      apply z.property j
      rw [labels,Fin.append_left] at eq
      exact Subtype.ext eq
    intro j eq
    rw [labels,Fin.append_right] at eq
    fin_cases j
    · exact zb (Subtype.ext (Subtype.ext eq.symm))
    exact zc (Subtype.ext (Subtype.ext eq.symm))
  have cases7 (i : Fin 7) : (∃ j : Fin 6,i=Fin.castAdd 1 j) ∨ i=6 := by
    by_cases h : i.val<6
    · exact .inl ⟨⟨i.val,h⟩,Fin.ext rfl⟩
    exact .inr (Fin.ext (by have t := i.isLt;omega))
  have once : Function.Injective label := by
    intro i j eq
    rcases cases7 i with ⟨x,rfl⟩|rfl <;> rcases cases7 j with ⟨y,rfl⟩|rfl
    · rw [renamed,renamed] at eq
      exact congrArg (Fin.castAdd 1) (labels_inj b c different eq)
    · rw [renamed,extra] at eq
      exact (fresh x eq).elim
    · rw [extra,renamed] at eq
      exact (fresh y eq.symm).elim
    rfl
  have avoided (i : Fin (p+1)) (j : Fin 7) : P.vertex i≠label j := by
    rcases cases7 j with ⟨x,rfl⟩|rfl
    · rw [renamed]
      exact away b c i x
    exact z.val.property i
  have physical (i j : Fin 7) : graph M i j=true ↔ G.Adj (label i) (label j) := by
    rcases cases7 i with ⟨x,rfl⟩|rfl <;> rcases cases7 j with ⟨y,rfl⟩|rfl
    · rw [renamed,renamed]
      simp only [graph,Fin.val_castAdd,x.isLt,y.isLt,dite_true,decide_eq_true_eq]
      exact geometry x y
    · rw [renamed,extra]
      simp [graph,M,x.isLt,hits]
    · rw [extra,renamed]
      rw [G.adj_comm]
      simp [graph,M,y.isLt,hits]
    rw [extra]
    simp [graph]
  have result := catalog F hit
  rcases result with ⟨route,certified⟩|⟨R,verified,fit⟩
  · exact detour (Odd35LocalRoute.extend G P Q label once avoided 0 3
      first last route (fun i j=>graph M i j=true) certified (fun i j=>(physical i j).mp))
  obtain ⟨rowLength,rowNodup,subset,walk,shares⟩ := verified
  obtain ⟨support,small,numerical⟩ : Fits M R := fit
  have knownEdges (i j : Fin 7) (hit : R.allowed i j=true) :
      G.Adj (label i) (label j) := by
    obtain ⟨edge,listed,same⟩ := List.any_eq_true.mp hit
    have existsEdge := (physical _ _).mp (List.all_eq_true.mp support edge listed)
    rcases (of_decide_eq_true same) with ⟨left,right⟩|⟨left,right⟩
    · rwa [left,right]
    rw [left,right]
    exact existsEdge.symm
  let row (i : Fin 5) : Outside P := ⟨label (R.atRow i),fun j=>avoided j _⟩
  have rowIdentity : Function.Injective R.atRow :=
    Odd35LocalRoute.injective 0 R.rows rowLength rowNodup
  have shared (i j : Fin 5) (differentRows : i≠j) (w : Exterior P Q apart) (awayTags : ∀ a,w≠tags a)
      (left : G.Adj (row i).val w.val.val) (right : G.Adj (row j).val w.val.val) : False := by
    let withZ (x : Option (Fin 7)) : V := x.elim w.val.val label
    have avoidsZ (x : Fin 7) : label x≠w.val.val := by
      refine Fin.addCases (m:=4) (n:=3) ?_ ?_ x
      · intro a
        simp only [label,Fin.append_left]
        intro eq
        exact w.property a (Subtype.ext eq)
      intro a
      simp only [label,Fin.append_right]
      exact fun eq=>awayTags a (Subtype.ext (Subtype.ext eq.symm))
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
    have safe (a : Fin (p+1)) (x : Option (Fin 7)) : P.vertex a≠withZ x := by
      cases x with
      | none => exact w.val.property a
      | some x => exact avoided a x
    apply detour
    refine Odd35LocalRoute.extend G P Q withZ named safe (some 0) (some 3) first last
      (R.route (R.atRow i) (R.atRow j)) (R.gain (R.atRow i) (R.atRow j)) (shares i j differentRows) ?_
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
  let n := R.carrier.length-1
  have inside (i : Fin 4) : R.atRow (i.castAdd 1)∈R.carrier :=
    List.contains_iff_mem.mp (subset i)
  have size : R.carrier.length=n+1 := by
    obtain ⟨i,_⟩ := List.mem_iff_get.mp (inside 0)
    have positive := Nat.zero_lt_of_lt i.isLt
    dsimp [n]
    omega
  obtain ⟨T,carrierTags⟩ := carrier G label once 0 R.carrier
    (fun i j=>R.allowed i j=true) walk knownEdges n size
  have atAny (i : Fin 5) (member : R.atRow i∈R.carrier) : ∃ j : Fin (n+1),T.vertex j=(row i).val := by
    obtain ⟨j,tag⟩ := List.mem_iff_get.mp member
    let x : Fin (n+1) := ⟨j.val,by have := j.isLt;omega⟩
    refine ⟨x,?_⟩
    rw [carrierTags]
    change label (atIndex 0 R.carrier j.val)=label (R.atRow i)
    apply congrArg label
    simpa only [atIndex,getElem?_pos R.carrier j.val j.isLt,Option.getD_some,List.get_eq_getElem] using tag
  have atCarrier (i : Fin 4) : ∃ j : Fin (n+1),T.vertex j=(row (i.castAdd 1)).val :=
    atAny _ (inside i)
  choose placement positions using atCarrier
  have injective : Function.Injective placement := by
    intro i j eq
    apply Fin.ext
    exact congrArg (fun x : Fin 5=>x.val) (rowIdentity (once
      ((positions i).symm.trans ((congrArg T.vertex eq).trans (positions j)))))
  have disjointT (i : Fin (p+1)) (j : Fin (n+1)) : P.vertex i≠T.vertex j := by
    rw [carrierTags]
    exact avoided i _
  have countQ (i : Fin 5) : contacts Q (row i).val ≤
      Fintype.card {j : Fin 4 // graph M (R.atRow i) (Fin.castAdd 3 j)=true} := by
    let embed (j : {j : Fin 4 // G.Adj (row i).val (Q.vertex j)}) :
        {j : Fin 4 // graph M (R.atRow i) (Fin.castAdd 3 j)=true} :=
      ⟨j.val,(physical _ _).mpr (by simpa only [row,label,Fin.append_left] using j.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>countQ i)
  change _≤costQ M R at sumQ
  have countExt (j : Fin 3) :
      Fintype.card {i : Fin 5 // G.Adj (row i).val (tags j).val.val}≤costTag M R j := by
    let embed (i : {i : Fin 5 // G.Adj (row i).val (tags j).val.val}) :
        {i : Fin 5 // graph M (R.atRow i) (Fin.natAdd 4 j)=true} :=
      ⟨i.val,(physical _ _).mpr (by simpa only [row,tags,label,Fin.append_right] using i.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumExt := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 3))) (fun j _=>countExt j)
  have saving := shift_le p R.carrier.length long roof small
  rw [size] at saving numerical
  exact C32DetachedRowCharge.impossible G minimum margin P Q apart standard row tags tagsInj shared
    T disjointT placement injective positions (Nat.add_le_add sumQ sumExt) (by omega)

#print axioms exclude
end Erdos556External.C18Q3FanExecute


namespace Erdos556External.C18ThreeMixed
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd34FanPhysical Odd35LocalRoute Odd31ThreeFanData C36ThreeFanData
open scoped Classical
set_option autoImplicit false
universe u

macro "c18ThreeMixedAnyFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd31ThreeDetour10 name.getId))

set_option maxHeartbeats 1800000 in
private theorem actual {V : Type u} (G : SimpleGraph V) {p : Nat}
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (b c : Exterior P Q apart) (mirror wing rim joined : Bool)
    (aLink : (mirror=false ∧ wing=true) ↔ G.Adj (Q.vertex 0) (Q.vertex 2))
    (dLink : (mirror=true ∧ wing=true) ↔ G.Adj (Q.vertex 1) (Q.vertex 3))
    (eLink : rim=true ↔ G.Adj (Q.vertex 0) (Q.vertex 3))
    (bLinks : ∀ r : Fin 4,
      (if mirror then r=1 ∨ r=3 else r=0 ∨ r=2) ↔ G.Adj (Q.vertex r) b.val.val)
    (cLinks : ∀ r : Fin 4,(r=0 ∨ r=3) ↔ G.Adj (Q.vertex r) c.val.val)
    (fLink : joined=true ↔ G.Adj b.val.val c.val.val) :
    ∀ i j,link (C18Q3FanData.mixedEdges mirror wing rim joined) i j ↔ G.Adj (labels b c i) (labels b c j) := by
  classical
  have s01 : G.Adj (Q.vertex 0) (Q.vertex 1) := Q.step 0
  have s12 : G.Adj (Q.vertex 1) (Q.vertex 2) := Q.step 1
  have s23 : G.Adj (Q.vertex 2) (Q.vertex 3) := Q.step 2
  have l0 : labels b c 0=Q.vertex 0 := rfl
  have l1 : labels b c 1=Q.vertex 1 := rfl
  have l2 : labels b c 2=Q.vertex 2 := rfl
  have l3 : labels b c 3=Q.vertex 3 := rfl
  have l4 : labels b c 4=b.val.val := rfl
  have l5 : labels b c 5=c.val.val := rfl
  have bReverse (r : Fin 4) : G.Adj b.val.val (Q.vertex r) ↔
      (if mirror then r=1 ∨ r=3 else r=0 ∨ r=2) :=
    (G.adj_comm _ _).trans (bLinks r).symm
  have cReverse (r : Fin 4) : G.Adj c.val.val (Q.vertex r) ↔ (r=0 ∨ r=3) :=
    (G.adj_comm _ _).trans (cLinks r).symm
  have aRev : G.Adj (Q.vertex 2) (Q.vertex 0) ↔ (mirror=false ∧ wing=true) := (G.adj_comm _ _).trans aLink.symm
  have dRev : G.Adj (Q.vertex 3) (Q.vertex 1) ↔ (mirror=true ∧ wing=true) := (G.adj_comm _ _).trans dLink.symm
  have eRev : G.Adj (Q.vertex 3) (Q.vertex 0) ↔ rim=true := (G.adj_comm _ _).trans eLink.symm
  have fRev : G.Adj c.val.val b.val.val ↔ joined=true := (G.adj_comm _ _).trans fLink.symm
  have tags (k : Tag) : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by fin_cases k <;> decide
  intro i j
  cases mirror <;> cases wing <;> cases rim <;> cases joined <;>
    rcases tags i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases tags j with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [link,C18Q3FanData.mixedEdges,l0,l1,l2,l3,l4,l5,G.irrefl,
      s01,s01.symm,s12,s12.symm,s23,s23.symm,←eLink,eRev,←aLink,←dLink,←fLink,
      ←bLinks,←cLinks,bReverse,cReverse,aRev,dRev,fRev]

theorem exclude {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (degreeFloor : 12≤δ)
    (stock : 17≤δ+surplus) (long : 12≤p) (roof : p≤15)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (catalogue : ∀ mirror wing rim joined,C18Q3FanData.Choice (C18Q3FanData.mixedEdges mirror wing rim joined))
    (b c : Exterior P Q apart) (different : b≠c)
    (mirror wing rim : Bool) (aLink : (mirror=false ∧ wing=true) ↔ G.Adj (Q.vertex 0) (Q.vertex 2))
    (dLink : (mirror=true ∧ wing=true) ↔ G.Adj (Q.vertex 1) (Q.vertex 3))
    (eLink : rim=true ↔ G.Adj (Q.vertex 0) (Q.vertex 3))
    (fromB : G.Adj (Q.vertex (if mirror then 1 else 0)) b.val.val)
    (toB : G.Adj (Q.vertex (if mirror then 3 else 2)) b.val.val)
    (fromC : G.Adj (Q.vertex 0) c.val.val) (toC : G.Adj (Q.vertex 3) c.val.val) : False := by
  classical
  let T := liftOutside P Q apart
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  have sparse (z : Exterior P Q apart) : contacts Q z.val.val≤2 := by
    have degree := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift z.val z.property
    change 2*contacts Q z.val.val≤5 at degree
    omega
  have bLinks (r : Fin 4) :
      (if mirror then r=1 ∨ r=3 else r=0 ∨ r=2) ↔ G.Adj (Q.vertex r) b.val.val := by
    cases mirror
    · exact (c18ThreeMixedAnyFact% Erdos556External.Odd31ThreeDetour10.fan_links) G Q _ _ _
        (by decide : (0 : Fin 4)≠2) fromB toB (sparse b) r
    · exact (c18ThreeMixedAnyFact% Erdos556External.Odd31ThreeDetour10.fan_links) G Q _ _ _
        (by decide : (1 : Fin 4)≠3) fromB toB (sparse b) r
  have cLinks (r : Fin 4) : (r=0 ∨ r=3) ↔ G.Adj (Q.vertex r) c.val.val :=
    (c18ThreeMixedAnyFact% Erdos556External.Odd31ThreeDetour10.fan_links) G Q _ _ _
      (by decide : (0 : Fin 4)≠3) fromC toC (sparse c) r
  let joined := decide (G.Adj b.val.val c.val.val)
  have fLink : joined=true ↔ G.Adj b.val.val c.val.val := Iff.of_eq decide_eq_true_eq
  exact C18Q3FanExecute.exclude G minimum margin degreeFloor stock long roof P Q apart standard detour b c different
    (C18Q3FanData.mixedEdges mirror wing rim joined) (actual G P Q apart b c mirror wing rim joined aLink dLink eLink bLinks cLinks fLink)
    (catalogue mirror wing rim joined)

#print axioms exclude
end Erdos556External.C18ThreeMixed
