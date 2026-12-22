module
public meta import Lean.PrivateName
import all C13Order49ThreeEdgeWindows

/-! Christian Hissibini, private. Check the incompatibilities of two stable contact lists
at distance seven in this three-edge motif. -/
namespace Erdos556External.C13Order49DistanceSeven3

open C13Order49WindowSearch (Signature Domains admitted)
open C13Order49ThreeEdgeWindows (signatures rows compatible)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "windowSearch%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order49WindowSearch name.getId))
macro "windowMotif%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order49ThreeEdgeWindows name.getId))

-- A palette index denotes a concrete stable list of attachments.
private def palette : Array (Signature 10) := #[[0, 2, 5, 8],[0, 3, 5, 7],[0, 3, 5, 8],[1, 3, 5, 7],[1, 3, 5, 8],[1, 3, 6, 8],[1, 3, 6, 9],[1, 3, 7, 9],[1, 4, 5, 7],[1, 4, 5, 8],[1, 4, 6, 8],[1, 4, 6, 9],[1, 4, 7, 9],[2, 4, 5, 8],[2, 4, 6, 8],[2, 4, 6, 9],[0, 2, 5],[0, 2, 8],[0, 3, 5],[0, 3, 7],[0, 3, 8],[0, 5, 7],[0, 5, 8],[1, 3, 5],[1, 3, 6],[1, 3, 7],[1, 3, 8],[1, 3, 9],[1, 4, 5],[1, 4, 6],[1, 4, 7],[1, 4, 8],[1, 4, 9],[1, 5, 7],[1, 5, 8],[1, 6, 8],[1, 6, 9],[1, 7, 9],[2, 4, 5],[2, 4, 6],[2, 4, 8],[2, 4, 9],[2, 5, 8],[2, 6, 8],[2, 6, 9],[3, 5, 7],[3, 5, 8],[3, 6, 8],[3, 6, 9],[3, 7, 9],[4, 5, 7],[4, 5, 8],[4, 6, 8],[4, 6, 9],[4, 7, 9],[0, 2],[0, 3],[0, 5],[0, 7],[0, 8],[1, 3],[1, 4],[1, 5],[1, 6],[1, 7],[1, 8],[1, 9],[2, 4],[2, 5],[2, 6],[2, 8],[2, 9],[3, 5],[3, 6],[3, 7],[3, 8],[3, 9],[4, 5],[4, 6],[4, 7],[4, 8],[4, 9],[5, 7],[5, 8],[6, 8],[6, 9],[7, 9],[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[],[],[]]
private abbrev Rank := Fin 100
private def label (i : Nat) : Signature 10 := palette[i]?.getD []
private def weight (i : Nat) := label i |>.length
private def byWeight : Array Nat := #[1267650600228229401496703205375,158456325028528675187087900671,154742504910672534362390527,36028797018963967,65535]
private def byAnchor : Array Nat := #[154742506027565241958596615,309485156242376428663873528,618974594471284123931762689,1238086433872419048342159614,2480564816036469865342631680,4966423404978025685655560991,9961861029345556244738395232,19889870955430331005176123786,39644343399622947953519519285,79346715237448400921140697280]
private def all : Nat := 1267650600228229401496703205375

private theorem covers : ∀ s∈signatures 3,∃ i : Rank,label i.val=s := by decide +kernel
private theorem present : ∀ i : Rank,all.testBit i.val=true := by decide +kernel
private theorem count : ∀ i : Rank,weight i.val≤4 := by decide +kernel

private theorem weight_correct : ∀ i : Rank,∀ q : Fin 5,q.val≤weight i.val →
    (byWeight[q.val]?.getD 0).testBit i.val=true := by decide +kernel

private theorem anchor_correct : ∀ i : Rank,∀ a : Fin 10,
    (byAnchor[a.val]?.getD 0).testBit i.val=true ↔ a∈label i.val := by decide +kernel

private def blockedAux (mask : Nat) : List (Fin 10)→Nat
  | [] => 0
  | a::rest => (if mask.testBit a.val then byAnchor[a.val]?.getD 0 else 0) ||| blockedAux mask rest

private def rawBlocked (d : Nat) (i : Nat) : Nat :=
  blockedAux ((windowMotif% Erdos556External.C13Order49ThreeEdgeWindows.bans) 3 d (label i)) (List.finRange 10)

private def table : Array Nat := #[158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,155980444949957914637289652223,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,153349822366332366365053157375,158456325028528675187087900671,158456325028528675187087900671,156908899978269028338857148415,155670959937830726559351177215,155980444949957914637289652223,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,151028533677088941709046317055,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,158456325028528675187087900671,108919380643999630124327632895,69285956573753627260760358911,158456325028528675187087900671,153349822366332366365053157375,154433019897392424779845206015,157837355008885985049638338559,156908899978269028338857148415,150719048660350067612412018687,150873791172034153986608070655,29652532503507624397193084927,138649284399962590788701913087,108919380643999630124327632895,69285956573753627260760358911,0,0,0]

private def blocked (i : Nat) : Nat := table[i]?.getD 0

private theorem correct_table : ∀ i : Rank, blocked i.val=rawBlocked 7 i.val := by
  decide +kernel

private theorem excluded : ∀ i : Rank,
    ((byWeight[5-weight i.val]?.getD 0) &&& blocked i.val)=(byWeight[5-weight i.val]?.getD 0) := by
  decide +kernel

private theorem blocked_find (mask : Nat) (C : List (Fin 10)) (i : Rank) :
    (blockedAux mask C).testBit i.val=true ↔ ∃ a∈C, mask.testBit a.val=true ∧ a∈label i.val := by
  induction C with
  | nil => simp [blockedAux]
  | cons a rest ih =>
    simp only [blockedAux,Nat.testBit_or,Bool.or_eq_true_iff,ih,List.mem_cons]
    by_cases hit : mask.testBit a.val=true
    · rw [ite_eq_left hit,anchor_correct]
      constructor
      · rintro (ha|⟨b,hb,yes,mem⟩)
        · exact ⟨a,Or.inl rfl,hit,ha⟩
        exact ⟨b,Or.inr hb,yes,mem⟩
      rintro ⟨b,rfl|hb,yes,mem⟩
      · exact Or.inl mem
      exact Or.inr ⟨b,hb,yes,mem⟩
    rw [ite_eq_right hit,Nat.zero_testBit]
    simp only [Bool.false_eq_true,false_or]
    constructor
    · rintro ⟨b,hb,yes,mem⟩
      exact ⟨b,Or.inr hb,yes,mem⟩
    rintro ⟨b,rfl|hb,yes,mem⟩
    · exact (hit yes).elim
    exact ⟨b,hb,yes,mem⟩

private theorem blocked_ok (i j : Rank)
    (ok : compatible 3 7 (label i.val) (label j.val)=true) :
    (blocked i.val).testBit j.val=false := by
  rw [correct_table i]
  apply Bool.eq_false_of_ne_true
  intro bad
  obtain ⟨a,_,fail,hits⟩ := (blocked_find _ _ j).mp bad
  have mark := ((windowMotif% Erdos556External.C13Order49ThreeEdgeWindows.marked) (label j.val) a.val).mpr
    ⟨a,hits,rfl⟩
  unfold compatible at ok
  have no := congrArg (fun x : Nat=>x.testBit a.val) (beq_iff_eq.mp ok)
  simp only [Nat.testBit_and,fail,mark,Bool.and_self,Nat.zero_testBit] at no
  contradiction

theorem pair (a b : Signature 10) (ha : a∈signatures 3) (hb : b∈signatures 3)
    (ok : compatible 3 7 a b=true) : a.length+b.length≤4 := by
  obtain ⟨i,rfl⟩ := covers a ha
  obtain ⟨j,rfl⟩ := covers b hb
  by_contra! high
  change 4<weight i.val+weight j.val at high
  have top := count i
  have rest := count j
  let p : Fin 5 := ⟨5-weight i.val,by omega⟩
  have enough := weight_correct j p (by dsimp only [p];omega)
  have safe := blocked_ok i j ok
  have impossible := congrArg (fun mask : Nat=>mask.testBit j.val) (excluded i)
  change ((byWeight[p.val]?.getD 0) &&& blocked i.val).testBit j.val=
      (byWeight[p.val]?.getD 0).testBit j.val at impossible
  simp only [Nat.testBit_and,enough,safe,Bool.and_false,Bool.false_eq_true] at impossible

#print axioms pair
end Erdos556External.C13Order49DistanceSeven3
