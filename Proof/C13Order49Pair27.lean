module
public meta import Lean.PrivateName
import all C13Order49Pair26
import all C13Order49Pair27FourCheck

/-! Six disjoint windows on a 27-vertex path save forty-two actual
attachments when there is a bridge between the two pentagons. -/
namespace Erdos556External.C13Order49Pair27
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

macro "pairRim27%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order49OneCutReduction name.getId))
macro "pairContacts27%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonMotifCharges name.getId))

macro "pairPay%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order49Pair26 `Erdos556External.C13Order49Pair26.pays))

private abbrev Apart {n : Nat} {G : Graph n} (R S : Rim G 5) :=
  Disjoint (Set.range R.vertices) (Set.range S.vertices)

private def selected : List (List Nat × Nat) :=
  [([0,1,7,8,9],8),([2,3,4,10,11],8),([5,6,13,14],6),([12,20,21],4),
   ([15,16,22,23,24],8),([17,18,19,25,26],8)]

private theorem verify :
    (selected.flatMap Prod.fst).Nodup ∧
    ∀ w∈selected, (∀ i∈w.1,i<27) ∧ w.1.Pairwise (·<·) ∧ w.2≤cap 1*w.1.length := by
  decide +kernel

private theorem coverage (w : List Nat × Nat) (hw : w∈selected) :
    C13PentagonEdgeWindowBits.search (w.1.map (·-w.1.headD 0)) (4*w.1.length-w.2+1)=false := by
  have a := C13Order49Pair27FourCheck.checked
  have b : C13PentagonEdgeWindowBits.search [0,8,9] 9=false := by decide +kernel
  unfold selected at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  · exact C13PentagonEdgeWindow4.checked
  · exact C13PentagonEdgeWindow0.checked
  · exact a
  · exact b
  · exact C13PentagonEdgeWindow4.checked
  · exact C13PentagonEdgeWindow0.checked

private theorem paid {n m : Nat} (G : Graph n) (R S : Rim G 5)
    (F : Fin m ↪ Fin n) (apart : Apart R S)
    (clearR : Disjoint (Set.range R.vertices) (Set.range F))
    (clearS : Disjoint (Set.range S.vertices) (Set.range F))
    (cross : ∀ a b : Fin 5, adjacent 1 (a.castAdd 5) (Fin.natAdd 5 b)=true →
      (relation G).Adj (R.vertices a) (S.vertices b))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced F F.injective)).Adj 27) :
    42+(∑ x : Fin m,(charge R F x+charge S F x))≤4*m := by
  have separate : Disjoint (Set.range ((pairRim27% Erdos556External.C13Order49OneCutReduction.motif) R S apart)) (Set.range F) := by
    rw [(pairRim27% Erdos556External.C13Order49OneCutReduction.image_motif)]
    exact Set.disjoint_union_left.mpr ⟨clearR,clearS⟩
  let A := (pairRim27% Erdos556External.C13Order49OneCutReduction.motif) R S apart
  have row (x : Fin m) :
      ((List.finRange 10).filter (fun a=>active 1 a && G.adj (F x) (A a))).length≤cap 1 := by
    have h := (pairContacts27% Erdos556External.C13PentagonMotifCharges.weight) 1 R S apart F x
    change ((List.finRange 10).filter (fun a=>active 1 a && G.adj (F x) (A a))).length=_ at h
    rw [h]
    exact Nat.add_le_add (C13Order47AttachmentSums.cap G R F short clearR x)
      (C13Order47AttachmentSums.cap G S F short clearS x)
  have result := pairPay% 1 G A F separate ((pairContacts27% Erdos556External.C13PentagonMotifCharges.embed_edges) 1 R S apart cross)
      short avoid walk (by decide) selected verify.1 verify.2
      (fun w hw labels ok=> C13PentagonEdgeWindowBits.bound _ labels ok _ (coverage w hw)) row
  simpa only [A,(pairContacts27% Erdos556External.C13PentagonMotifCharges.weight),
    show (selected.map Prod.snd).sum=42 by decide +kernel,
    show (1 : Fin 2)≠0 by decide,if_false,show cap (1 : Fin 2)=4 by rfl] using result

theorem one_edge {n m : Nat} (G : Graph n) (R S : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Apart R S)
    (clearR : Disjoint (Set.range R.vertices) (Set.range F))
    (clearS : Disjoint (Set.range S.vertices) (Set.range F))
    (cross : 0<C13RimCutContacts.count R S)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced F F.injective)).Adj 27) :
    42 + (∑ x : Fin m,(charge R F x+charge S F x)) ≤ 4*m := by
  obtain ⟨i,j,edge⟩ := C13Order48TwoConnectedRims.aBridge G R S cross
  let R' := shifted R i
  let S' := shifted S j
  have rRange := (pairRim27% Erdos556External.C13Order49OneCutReduction.shift_range) R i
  have sRange := (pairRim27% Erdos556External.C13Order49OneCutReduction.shift_range) S j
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
  change 42+(∑ x : Fin m,((touches R' (F x)).card+(touches S' (F x)).card))≤4*m at result
  simp_rw [R',S',(pairRim27% Erdos556External.C13Order49OneCutReduction.shift_contacts)] at result
  exact result

#print axioms one_edge
end Erdos556External.C13Order49Pair27
