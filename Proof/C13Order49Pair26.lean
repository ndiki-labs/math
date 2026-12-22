module
public meta import Lean.PrivateName
import all C13PentagonMotifCharges
import all C13PentagonEdgeWindowsChecked

/-! Six disjoint windows on a 26-vertex path save forty actual
attachments when there is a bridge between the two pentagons. -/
namespace Erdos556External.C13Order49Pair26
open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open Erdos556.OddWindows (Path)
open C13Order47AttachmentSums (charge)
open C13PentagonMotifWindows
open C12SpokeNormalization (shifted)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rim%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order49OneCutReduction name.getId))
macro "contact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonMotifCharges name.getId))

private abbrev Apart {n : Nat} {G : Graph n} (R S : Rim G 5) :=
  Disjoint (Set.range R.vertices) (Set.range S.vertices)

private theorem pays {n m q : Nat} (mode : Fin 2) (G : Graph n)
    (A : Fin 10 ↪ Fin n) (F : Fin m ↪ Fin n) (separate : Disjoint (Set.range A) (Set.range F))
    (embed : ∀ {a b},(core mode).Adj a b → (relation G).Adj (A a) (A b))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced F F.injective)).Adj q) (positive : 0<q)
    (pack : List (List Nat × Nat))
    (once : (pack.flatMap Prod.fst).Nodup)
    (legal : ∀ w∈pack, (∀ i∈w.1,i<q) ∧ w.1.Pairwise (·<·) ∧ w.2≤cap mode*w.1.length)
    (paid : ∀ w∈pack, ∀ labels,
      C13Order49WindowSearch.admitted (compatible mode) (rows mode (w.1.map (·-w.1.headD 0))) labels →
      (labels.map List.length).sum≤cap mode*w.1.length-w.2)
    (bill : ∀ x : Fin m, ((List.finRange 10).filter
      (fun a => active mode a && G.adj (F x) (A a))).length ≤ cap mode) :
    (pack.map Prod.snd).sum + (∑ x : Fin m, ((List.finRange 10).filter
      (fun a => active mode a && G.adj (F x) (A a))).length) ≤ cap mode*m := by
  classical
  let charge (x : Fin m) := ((List.finRange 10).filter
    (fun a => active mode a && G.adj (F x) (A a))).length
  let loss (x : Fin m) := cap mode-charge x
  let index (i : Nat) := walk.vertex ⟨i%q,Nat.mod_lt _ positive⟩
  let occupied := pack.flatMap Prod.fst
  have distinct : occupied.Nodup := once
  have small (i : Nat) (hi : i∈occupied) : i<q := by
    obtain ⟨w,hw,hi⟩ := List.mem_flatMap.mp hi
    exact (legal w hw).1 i hi
  have different : (occupied.map index).Nodup := List.Nodup.map_on (fun i hi j hj eq => by
    have same := congrArg Fin.val (walk.injective eq)
    change i%q=j%q at same
    rwa [Nat.mod_eq_of_lt (small i hi),Nat.mod_eq_of_lt (small j hj)] at same) distinct
  have debit (w : List Nat × Nat) (hw : w∈pack) : w.2≤(w.1.map (loss ∘ index)).sum := by
    obtain ⟨fit,order,saving⟩ := legal w hw
    let label (i : Nat) := (List.finRange 10).filter (fun a => active mode a && G.adj (F (index i)) (A a))
    have eq (i : Nat) (hi : i∈w.1) : index i=walk.vertex ⟨i,fit i hi⟩ :=
      congrArg walk.vertex (Fin.ext (Nat.mod_eq_of_lt (fit i hi)))
    have base (i : Nat) (hi : i∈w.1) : w.1.headD 0 ≤ i := by
      cases hs : w.1 with
      | nil => simp [hs] at hi
      | cons first rest =>
        rw [hs] at hi order
        simp only [List.headD_cons]
        rcases List.mem_cons.mp hi with rfl|ht
        · exact le_rfl
        exact ((List.pairwise_cons.mp order).1 i ht).le
    have permit := sound mode G A F separate @embed short avoid walk w.1 fit order (w.1.headD 0)
      base label (fun i hi=>by simp only [label,eq i hi])
    have upper := paid w hw _ permit
    have count : ((w.1.map (loss ∘ index)).sum)+((w.1.map (charge ∘ index)).sum) =
        cap mode*w.1.length := by
      induction w.1 with
      | nil => simp
      | cons i tail ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Function.comp_apply,Nat.mul_succ]
        have point : loss (index i)+charge (index i)=cap mode := Nat.sub_add_cancel (bill _)
        omega
    change ((w.1.map label).map List.length).sum≤_ at upper
    rw [List.map_map] at upper
    change (w.1.map (charge ∘ index)).sum≤_ at upper
    omega
  have covered : (pack.map Prod.snd).sum≤((occupied.map index).map loss).sum := by
    change (pack.map Prod.snd).sum≤((pack.flatMap Prod.fst).map index |>.map loss).sum
    rw [List.map_map]
    have add (p : List (List Nat × Nat)) (each : ∀ w∈p,w.2≤(w.1.map (loss ∘ index)).sum) :
        (p.map Prod.snd).sum≤((p.flatMap Prod.fst).map (loss ∘ index)).sum := by
      induction p with
      | nil => simp
      | cons w rest ih =>
        simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
        exact Nat.add_le_add (each w (List.mem_cons_self ..))
          (ih (fun v hv => each v (List.mem_cons_of_mem _ hv)))
    exact add pack debit
  rw [←List.sum_toFinset _ different] at covered
  have total := covered.trans (Finset.sum_le_sum_of_subset (f:=loss)
    (Finset.subset_univ (occupied.map index).toFinset))
  have exact : (∑ x : Fin m,loss x)+(∑ x : Fin m,charge x)=cap mode*m := by
    rw [←Finset.sum_add_distrib]
    simp_rw [(show ∀ x : Fin m,loss x+charge x=cap mode from fun x=>Nat.sub_add_cancel (bill x))]
    simp [Nat.mul_comm]
  change (pack.map Prod.snd).sum+(∑ x : Fin m,charge x)≤_
  omega

private def selected : List (List Nat × Nat) :=
  [([0,1,2,8,9],8),([3,4,5,11,12],8),([6,7,15],4),([10,18,19],4),
    ([13,14,20,21,22],8),([16,17,23,24,25],8)]

private theorem verify :
    (selected.flatMap Prod.fst).Nodup ∧
    ∀ w∈selected, (∀ i∈w.1,i<26) ∧ w.1.Pairwise (·<·) ∧ w.2≤cap 1*w.1.length := by
  decide +kernel

private theorem coverage (w : List Nat × Nat) (hw : w∈selected) :
    C13PentagonEdgeWindowBits.search (w.1.map (·-w.1.headD 0)) (4*w.1.length-w.2+1)=false := by
  have a : C13PentagonEdgeWindowBits.search [0,1,9] 9=false := by decide +kernel
  have b : C13PentagonEdgeWindowBits.search [0,8,9] 9=false := by decide +kernel
  unfold selected at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  · exact C13PentagonEdgeWindow0.checked
  · exact C13PentagonEdgeWindow0.checked
  · exact a
  · exact b
  · exact C13PentagonEdgeWindow4.checked
  · exact C13PentagonEdgeWindow4.checked

private theorem paid {n m : Nat} (G : Graph n) (R S : Rim G 5)
    (F : Fin m ↪ Fin n) (apart : Apart R S)
    (clearR : Disjoint (Set.range R.vertices) (Set.range F))
    (clearS : Disjoint (Set.range S.vertices) (Set.range F))
    (cross : ∀ a b : Fin 5, adjacent 1 (a.castAdd 5) (Fin.natAdd 5 b)=true →
      (relation G).Adj (R.vertices a) (S.vertices b))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced F F.injective)).Adj 26) :
    40+(∑ x : Fin m,(charge R F x+charge S F x))≤4*m := by
  have separate : Disjoint (Set.range ((rim% Erdos556External.C13Order49OneCutReduction.motif) R S apart)) (Set.range F) := by
    rw [(rim% Erdos556External.C13Order49OneCutReduction.image_motif)]
    exact Set.disjoint_union_left.mpr ⟨clearR,clearS⟩
  let A := (rim% Erdos556External.C13Order49OneCutReduction.motif) R S apart
  have row (x : Fin m) :
      ((List.finRange 10).filter (fun a=>active 1 a && G.adj (F x) (A a))).length≤cap 1 := by
    have h := (contact% Erdos556External.C13PentagonMotifCharges.weight) 1 R S apart F x
    change ((List.finRange 10).filter (fun a=>active 1 a && G.adj (F x) (A a))).length=_ at h
    rw [h]
    exact Nat.add_le_add (C13Order47AttachmentSums.cap G R F short clearR x)
      (C13Order47AttachmentSums.cap G S F short clearS x)
  have result := pays 1 G A F separate ((contact% Erdos556External.C13PentagonMotifCharges.embed_edges) 1 R S apart cross)
      short avoid walk (by decide) selected verify.1 verify.2
      (fun w hw labels ok=> C13PentagonEdgeWindowBits.bound _ labels ok _ (coverage w hw)) row
  simpa only [A,(contact% Erdos556External.C13PentagonMotifCharges.weight),
    show (selected.map Prod.snd).sum=40 by decide +kernel,
    show (1 : Fin 2)≠0 by decide,if_false,show cap (1 : Fin 2)=4 by rfl] using result

theorem one_edge {n m : Nat} (G : Graph n) (R S : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Apart R S)
    (clearR : Disjoint (Set.range R.vertices) (Set.range F))
    (clearS : Disjoint (Set.range S.vertices) (Set.range F))
    (cross : 0<C13RimCutContacts.count R S)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced F F.injective)).Adj 26) :
    40 + (∑ x : Fin m,(charge R F x+charge S F x)) ≤ 4*m := by
  obtain ⟨i,j,edge⟩ := C13Order48TwoConnectedRims.aBridge G R S cross
  let R' := shifted R i
  let S' := shifted S j
  have rRange := (rim% Erdos556External.C13Order49OneCutReduction.shift_range) R i
  have sRange := (rim% Erdos556External.C13Order49OneCutReduction.shift_range) S j
  have apart' : Apart R' S' := by change Disjoint (Set.range (shifted R i).vertices) (Set.range (shifted S j).vertices); rwa [rRange,sRange]
  have clearR' : Disjoint (Set.range R'.vertices) (Set.range F) := by
    change Disjoint (Set.range (shifted R i).vertices) (Set.range F)
    rwa [rRange]
  have clearS' : Disjoint (Set.range S'.vertices) (Set.range F) := by
    change Disjoint (Set.range (shifted S j).vertices) (Set.range F)
    rwa [sRange]
  have allowed : ∀ a b : Fin 5,adjacent 1 (a.castAdd 5) (Fin.natAdd 5 b)=true→a=0 ∧ b=0 := by decide +kernel
  have decode (a b : Fin 5) (h : adjacent 1 (a.castAdd 5) (Fin.natAdd 5 b)=true) :
      (relation G).Adj (R'.vertices a) (S'.vertices b) := by
    obtain ⟨rfl,rfl⟩ := allowed a b h
    have atZero : ∀ a : Fin 5,RamseyC9.cycleStep a 0=a := by decide +kernel
    simpa [R',S',shifted,C12SpokeNormalization.idx,atZero] using edge
  have result := paid G R' S' F apart' clearR' clearS' decode short avoid walk
  change 40+(∑ x : Fin m,((touches R' (F x)).card+(touches S' (F x)).card))≤4*m at result
  simp_rw [R',S',(rim% Erdos556External.C13Order49OneCutReduction.shift_contacts)] at result
  exact result

#print axioms one_edge
end Erdos556External.C13Order49Pair26
