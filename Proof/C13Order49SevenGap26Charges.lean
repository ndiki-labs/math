module
public meta import Lean.PrivateName
import all C13Order49SevenGap26
import all C13PentagonMotifCharges
import all C13PentagonStrongMotifs

/-! Christian Hissibini, private. Transfer the checked windows for three-edge motifs
to the actual two pentagons and their bipartite remainder. -/
namespace Erdos556External.C13Order49SevenGap26Charges

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open Erdos556.OddWindows (Path)
open C13Order47AttachmentSums (charge)
open C13Order49ThreeEdgeWindows (active adjacent core cap)
open C13RimCutContacts (count)
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 16384

macro "sevenGapMotif%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order49OneCutReduction name.getId))

macro "sevenGapCharge%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonMotifCharges name.getId))

private abbrev Apart {n : Nat} {G : Graph n} (R S : Rim G 5) :=
  Disjoint (Set.range R.vertices) (Set.range S.vertices)

private abbrev motif {n : Nat} {G : Graph n} (R S : Rim G 5) (apart : Apart R S) :
    Fin 10 ↪ Fin n := (sevenGapMotif% Erdos556External.C13Order49OneCutReduction.motif) R S apart

private theorem embed_edges {n : Nat} {G : Graph n} (mode : Fin 4) (R S : Rim G 5) (apart : Apart R S)
    (across : ∀ a b : Fin 5, adjacent mode (a.castAdd 5) (Fin.natAdd 5 b)=true →
      (relation G).Adj (R.vertices a) (S.vertices b)) :
    ∀ {i j},(core mode).Adj i j→(relation G).Adj (motif R S apart i) (motif R S apart j) := by
  have left : ∀ k : Fin 4,∀ a b : Fin 5,adjacent k (a.castAdd 5) (b.castAdd 5)=true →
      b=Erdos556.next a ∨ a=Erdos556.next b := by decide +kernel
  have right : ∀ k : Fin 4,∀ a b : Fin 5,adjacent k (Fin.natAdd 5 a) (Fin.natAdd 5 b)=true →
      b=Erdos556.next a ∨ a=Erdos556.next b := by decide +kernel
  intro i j edge
  rcases (sevenGapMotif% Erdos556External.C13Order49OneCutReduction.addresses) i with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
    rcases (sevenGapMotif% Erdos556External.C13Order49OneCutReduction.addresses) j with ⟨b,rfl⟩|⟨b,rfl⟩
  · simp only [(sevenGapMotif% Erdos556External.C13Order49OneCutReduction.motif_left)]
    rcases left mode a b edge with move|move
    · rw [move]; exact R.follows _ _ rfl
    rw [move]; exact (relation G).symmetric (R.follows _ _ rfl)
  · simpa only [(sevenGapMotif% Erdos556External.C13Order49OneCutReduction.motif_left),
      (sevenGapMotif% Erdos556External.C13Order49OneCutReduction.motif_right)] using across a b edge
  · simpa only [(sevenGapMotif% Erdos556External.C13Order49OneCutReduction.motif_left),
      (sevenGapMotif% Erdos556External.C13Order49OneCutReduction.motif_right)] using
        (relation G).symmetric (across b a ((core mode).symmetric edge))
  simp only [(sevenGapMotif% Erdos556External.C13Order49OneCutReduction.motif_right)]
  rcases right mode a b edge with move|move
  · rw [move]; exact S.follows _ _ rfl
  rw [move]; exact (relation G).symmetric (S.follows _ _ rfl)

private theorem paid {n m : Nat} (G : Graph n) (mode : Fin 4) (R S : Rim G 5)
    (F : Fin m ↪ Fin n) (apart : Apart R S)
    (clearR : Disjoint (Set.range R.vertices) (Set.range F))
    (clearS : Disjoint (Set.range S.vertices) (Set.range F))
    (cross : ∀ a b : Fin 5, adjacent mode (a.castAdd 5) (Fin.natAdd 5 b)=true →
      (relation G).Adj (R.vertices a) (S.vertices b))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced F F.injective)).Adj 26) :
    48 + (∑ x : Fin m,(charge R F x+charge S F x)) ≤ cap mode*m := by
  have separate : Disjoint (Set.range (motif R S apart)) (Set.range F) := by
    rw [(sevenGapMotif% Erdos556External.C13Order49OneCutReduction.image_motif)]
    exact Set.disjoint_union_left.mpr ⟨clearR,clearS⟩
  have row (x : Fin m) :
      ((List.finRange 10).filter (fun a => active mode a &&
        G.adj (F x) (motif R S apart a))).length ≤ cap mode := by
    change ((List.finRange 10).filter (fun a=>C13PentagonMotifWindows.active 1 a &&
      G.adj (F x) (motif R S apart a))).length ≤ cap mode
    rw [(sevenGapCharge% Erdos556External.C13PentagonMotifCharges.weight)]
    change charge R F x+charge S F x≤4
    have l := C13Order47AttachmentSums.cap G R F short clearR x
    have r := C13Order47AttachmentSums.cap G S F short clearS x
    exact Nat.add_le_add l r
  have result := C13Order49SevenGap26.pays mode G (motif R S apart) F separate
    (embed_edges mode R S apart cross) short avoid walk row
  change 48 + (∑ x : Fin m,((List.finRange 10).filter
    (fun a=>C13PentagonMotifWindows.active 1 a && G.adj (F x) (motif R S apart a))).length)≤4*m at result
  change 48+(∑ x : Fin m,(charge R F x+charge S F x))≤4*m
  simpa only [(sevenGapCharge% Erdos556External.C13PentagonMotifCharges.weight),
    show (1 : Fin 2)≠0 by decide,ite_eq_right,ite_false] using result


private def modeOf (i j : Fin 5) : Fin 4 :=
  if i=1 then if j=0 then 0 else 1 else if j=0 then 2 else 3

private theorem classify : ∀ i j : Fin 5,(i=1 ∨ i=2)→(j=0 ∨ j=2)→
    ∀ a b : Fin 5,adjacent (modeOf i j) (a.castAdd 5) (Fin.natAdd 5 b)=true →
      (a=0 ∧ b=1) ∨ (a=0 ∧ b=4) ∨ (a=i ∧ b=j) := by
  decide +kernel

private theorem same_charge {n m : Nat} {G : Graph n} (P R : Rim G 5) (F : Fin m ↪ Fin n)
    (same : Set.range P.vertices=Set.range R.vertices) (x : Fin m) :
    charge P F x=charge R F x := by
  classical
  have equality : (touches P (F x)).map P.vertices=(touches R (F x)).map R.vertices := by
    ext z
    have legal (S : Rim G 5) : z∈(touches S (F x)).map S.vertices ↔
        z∈Set.range S.vertices ∧ (relation G).Adj z (F x) := by
      constructor
      · intro hz
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
        exact ⟨⟨i,rfl⟩,(touches_iff S _ _).mp hi⟩
      rintro ⟨⟨i,rfl⟩,atI⟩
      exact Finset.mem_map.mpr ⟨i,(touches_iff S _ _).mpr atI,rfl⟩
    rw [legal P,legal R,same]
  have sizes := congrArg Finset.card equality
  simpa only [Finset.card_map,charge] using sizes

theorem strong {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range F))
    (qc : Disjoint (Set.range Q.vertices) (Set.range F))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (rich : 6≤count P Q) (walk : Path (relation (G.induced F F.injective)).Adj 26) :
    48+(∑ x : Fin m,(charge P F x+charge Q F x))≤4*m := by
  obtain ⟨M⟩ := C13PentagonStrongMotifs.recruit G P Q short apart rich
  let k := modeOf M.i M.j
  have separate : Disjoint (Set.range M.left.vertices) (Set.range M.right.vertices) := by
    rwa [M.sameLeft,M.sameRight]
  have cleanL : Disjoint (Set.range M.left.vertices) (Set.range F) := by rwa [M.sameLeft]
  have cleanR : Disjoint (Set.range M.right.vertices) (Set.range F) := by rwa [M.sameRight]
  have permits (a b : Fin 5) (h : adjacent k (a.castAdd 5) (Fin.natAdd 5 b)=true) :
      (relation G).Adj (M.left.vertices a) (M.right.vertices b) := by
    rcases classify M.i M.j M.leftLabel M.rightLabel a b h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact M.first
    · exact M.last
    exact M.extra
  have bill := paid G k M.left M.right F separate cleanL cleanR permits short avoid walk
  simp_rw [same_charge M.left P F M.sameLeft,same_charge M.right Q F M.sameRight] at bill
  exact bill

#print axioms strong
end Erdos556External.C13Order49SevenGap26Charges
