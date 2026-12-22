module
public meta import Lean.PrivateName
import all C13PentagonMotifWindows
import all C13Order49OneCutReduction

/-! Christian Hissibini, private. Embed each checked motif into the actual
pair of pentagons and charge its windows to their physical cut with the remainder. -/
namespace Erdos556External.C13PentagonMotifCharges

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open Erdos556.OddWindows (Path)
open C13Order47AttachmentSums (charge)
open C13PentagonMotifWindows (active adjacent core cap check credit pays Certificate certificate_of_check)
open C12SpokeNormalization (shifted)
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 16384

macro "motif49%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order49OneCutReduction name.getId))

private abbrev Apart {n : Nat} {G : Graph n} (R S : Rim G 5) :=
  Disjoint (Set.range R.vertices) (Set.range S.vertices)

private abbrev motif {n : Nat} {G : Graph n} (R S : Rim G 5) (apart : Apart R S) :
    Fin 10 ↪ Fin n := (motif49% Erdos556External.C13Order49OneCutReduction.motif) R S apart

private theorem embed_edges {n : Nat} {G : Graph n} (mode : Fin 2) (R S : Rim G 5) (apart : Apart R S)
    (across : ∀ a b : Fin 5, adjacent mode (a.castAdd 5) (Fin.natAdd 5 b)=true →
      (relation G).Adj (R.vertices a) (S.vertices b)) :
    ∀ {i j},(core mode).Adj i j→(relation G).Adj (motif R S apart i) (motif R S apart j) := by
  have left : ∀ k : Fin 2,∀ a b : Fin 5,adjacent k (a.castAdd 5) (b.castAdd 5)=true →
      b=Erdos556.next a ∨ a=Erdos556.next b := by decide +kernel
  have right : ∀ k : Fin 2,∀ a b : Fin 5,adjacent k (Fin.natAdd 5 a) (Fin.natAdd 5 b)=true →
      b=Erdos556.next a ∨ a=Erdos556.next b := by decide +kernel
  intro i j edge
  rcases (motif49% Erdos556External.C13Order49OneCutReduction.addresses) i with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
    rcases (motif49% Erdos556External.C13Order49OneCutReduction.addresses) j with ⟨b,rfl⟩|⟨b,rfl⟩
  · simp only [(motif49% Erdos556External.C13Order49OneCutReduction.motif_left)]
    rcases left mode a b edge with move|move
    · rw [move]; exact R.follows _ _ rfl
    rw [move]; exact (relation G).symmetric (R.follows _ _ rfl)
  · simpa only [(motif49% Erdos556External.C13Order49OneCutReduction.motif_left),
      (motif49% Erdos556External.C13Order49OneCutReduction.motif_right)] using across a b edge
  · simpa only [(motif49% Erdos556External.C13Order49OneCutReduction.motif_left),
      (motif49% Erdos556External.C13Order49OneCutReduction.motif_right)] using
        (relation G).symmetric (across b a ((core mode).symmetric edge))
  simp only [(motif49% Erdos556External.C13Order49OneCutReduction.motif_right)]
  rcases right mode a b edge with move|move
  · rw [move]; exact S.follows _ _ rfl
  rw [move]; exact (relation G).symmetric (S.follows _ _ rfl)

private theorem weight {n m : Nat} {G : Graph n} (mode : Fin 2)
    (R S : Rim G 5) (apart : Apart R S) (F : Fin m ↪ Fin n) (x : Fin m) :
    ((List.finRange 10).filter
      (fun a=>active mode a && G.adj (F x) (motif R S apart a))).length =
      charge R F x+(if mode=0 then 0 else charge S F x) := by
  classical
  let predicate (a : Fin 10) := active mode a && G.adj (F x) (motif R S apart a)
  have hN : ((List.finRange 10).filter predicate).Nodup :=
    (List.nodup_finRange 10).filter _
  have tally : ((List.finRange 10).filter predicate).toFinset =
      Finset.univ.filter (fun a=>predicate a=true) := by
    ext a
    simp
  change ((List.finRange 10).filter predicate).length=_
  rw [←List.toFinset_card_of_nodup hN,tally,Finset.card_eq_sum_ones,Finset.sum_filter,
    (motif49% Erdos556External.C13Order49OneCutReduction.sum_addresses)]
  have left (a : Fin 5) : active mode (a.castAdd 5)=true :=
    (by decide +kernel : ∀ k : Fin 2, ∀ a : Fin 5,active k (a.castAdd 5)=true) mode a
  have right (a : Fin 5) : active mode (Fin.natAdd 5 a)=(mode != 0) :=
    (by decide +kernel : ∀ k : Fin 2, ∀ a : Fin 5,active k (Fin.natAdd 5 a)=(k != 0)) mode a
  have count (P : Rim G 5) : charge P F x=
      ∑ i : Fin 5,if G.adj (F x) (P.vertices i)=true then 1 else 0 := by
    change (touches P (F x)).card=_
    have eq : touches P (F x)=Finset.univ.filter (fun i=>G.adj (F x) (P.vertices i)=true) := by
      ext i
      simp only [touches_iff,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨(relation G).symmetric,(relation G).symmetric⟩
    rw [eq,Finset.card_eq_sum_ones,Finset.sum_filter]
  simp only [predicate,left,right,Bool.true_and,
    (motif49% Erdos556External.C13Order49OneCutReduction.motif_left),
    (motif49% Erdos556External.C13Order49OneCutReduction.motif_right)]
  by_cases h : mode=0
  · subst mode
    simp [count]
  simp [h,count]

private theorem paid {n m q : Nat} (G : Graph n) (mode : Fin 2) (R S : Rim G 5)
    (F : Fin m ↪ Fin n) (apart : Apart R S)
    (clearR : Disjoint (Set.range R.vertices) (Set.range F))
    (clearS : Disjoint (Set.range S.vertices) (Set.range F))
    (cross : ∀ a b : Fin 5, adjacent mode (a.castAdd 5) (Fin.natAdd 5 b)=true →
      (relation G).Adj (R.vertices a) (S.vertices b))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced F F.injective)).Adj q) (positive : 0<q)
    (checked : Certificate mode q) :
    credit mode q + (∑ x : Fin m,(charge R F x+(if mode=0 then 0 else charge S F x))) ≤ cap mode*m := by
  have separate : Disjoint (Set.range (motif R S apart)) (Set.range F) := by
    rw [(motif49% Erdos556External.C13Order49OneCutReduction.image_motif)]
    exact Set.disjoint_union_left.mpr ⟨clearR,clearS⟩
  have row (x : Fin m) :
      ((List.finRange 10).filter (fun a => active mode a &&
        G.adj (F x) (motif R S apart a))).length ≤ cap mode := by
    rw [weight]
    have l := C13Order47AttachmentSums.cap G R F short clearR x
    have r := C13Order47AttachmentSums.cap G S F short clearS x
    by_cases h : mode=0
    · simpa [cap,h] using l
    simpa [cap,h] using Nat.add_le_add l r
  have result := pays mode G (motif R S apart) F separate
    (embed_edges mode R S apart cross) short avoid walk positive checked row
  simpa only [weight] using result

theorem single {n m q : Nat} (G : Graph n) (R S : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Apart R S)
    (clearR : Disjoint (Set.range R.vertices) (Set.range F))
    (clearS : Disjoint (Set.range S.vertices) (Set.range F))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced F F.injective)).Adj q) (positive : 0<q)
    (checked : check 0 q=true) :
    credit 0 q + (∑ x : Fin m,charge R F x) ≤ 2*m := by
  have none : ∀ a b : Fin 5, adjacent 0 (a.castAdd 5) (Fin.natAdd 5 b)≠true := by decide +kernel
  simpa [cap] using paid G 0 R S F apart clearR clearS (fun a b h=>(none a b h).elim)
    short avoid walk positive (certificate_of_check 0 q checked)

theorem one_edge {n m q : Nat} (G : Graph n) (R S : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Apart R S)
    (clearR : Disjoint (Set.range R.vertices) (Set.range F))
    (clearS : Disjoint (Set.range S.vertices) (Set.range F))
    (cross : 0<C13RimCutContacts.count R S)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced F F.injective)).Adj q) (positive : 0<q)
    (checked : Certificate 1 q) :
    credit 1 q + (∑ x : Fin m,(charge R F x+charge S F x)) ≤ 4*m := by
  obtain ⟨i,j,edge⟩ := C13Order48TwoConnectedRims.aBridge G R S cross
  let R' := shifted R i
  let S' := shifted S j
  have rRange := (motif49% Erdos556External.C13Order49OneCutReduction.shift_range) R i
  have sRange := (motif49% Erdos556External.C13Order49OneCutReduction.shift_range) S j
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
  have result := paid G 1 R' S' F apart' clearR' clearS' decode short avoid walk positive checked
  change credit 1 q+(∑ x : Fin m,((touches R' (F x)).card+(touches S' (F x)).card))≤4*m at result
  simp_rw [R',S',(motif49% Erdos556External.C13Order49OneCutReduction.shift_contacts)] at result
  exact result

#print axioms single
#print axioms one_edge
end Erdos556External.C13PentagonMotifCharges
