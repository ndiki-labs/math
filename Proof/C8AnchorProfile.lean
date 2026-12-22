module
public meta import Lean.PrivateName
import all C8AnchorChord

/-! Christian Hissibini, private. Normalize the attachments of one
exterior vertex and consume a finite certificate of excluded chords. -/
namespace Erdos556External.C8AnchorProfile
open RamseyC9 ExteriorBlockReduction C8AnchorChord
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

private def separated {m : Nat} (i j : Fin m) : Bool :=
  !(decide (cycleStep i 1=j ∨ cycleStep j 1=i ∨ cycleStep i 6=j ∨ cycleStep j 6=i))

def increasing (m : Nat) : Nat → Nat → List (List (Fin m))
  | 0,_ => [[]]
  | k+1,low =>
    ((List.finRange m).filter (fun x=>decide (low≤x.val))).flatMap
      (fun x=>(increasing m k (x.val+1)).map (fun row=>x::row))

def normalized (m k : Nat) : List (List (Fin m)) :=
  (((List.finRange m).take 1).flatMap
    (fun x=>(increasing m (k-1) 1).map (fun tail=>x::tail))).filter
    (fun xs=>decide (xs.Pairwise (fun i j=>separated i j=true)))

private theorem covered {m : Nat} (xs : List (Fin m)) (low : Nat)
    (above : ∀ i∈xs,low ≤ i.val) (sorted : xs.Pairwise (· < ·)) : xs∈increasing m xs.length low := by
  induction xs generalizing low with
  | nil => simp [increasing]
  | cons a rest ih =>
    have bound := above a (by simp)
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    change a::rest ∈ ((List.finRange m).filter (fun x=>decide (low≤x.val))).flatMap
      (fun x=>(increasing m rest.length (x.val+1)).map (fun row=>x::row))
    exact List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr
      ⟨List.mem_finRange _,decide_eq_true bound⟩,List.mem_map.mpr
      ⟨rest,ih (a.val+1) (fun b mem=>by have ord := first b mem;exact ord) tail,rfl⟩⟩

private theorem rotateZero {m : Nat} (i : Fin m) : cycleStep i 0=i :=
  Fin.ext (by simp [cycleStep,Nat.mod_eq_of_lt i.isLt])

private theorem rotateNext {m : Nat} (i j : Fin m) :
    cycleStep i (cycleStep j 1).val=cycleStep (cycleStep i j.val) 1 := by
  apply Fin.ext
  change (i.val+(j.val+1)%m)%m=((i.val+j.val)%m+1)%m
  rw [Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]

macro "anchorBaseFact%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8LongestAttachments h.getId))

macro "anchorBrandtFact%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BrandtNine h.getId))

macro "anchorOrder21Fact%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OrderTwentyOne h.getId))

theorem choose_profile {n m k : Nat} (G : Graph n) (f : Fin m → Fin n)
    (lo : 9≤m) (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    (x : Fin n) (away : ∀ i,x≠f i) (positive : 1≤k) (attaches : k≤G.neighbourCountOn f x) :
    ∃ g : Fin m → Fin n,Function.Injective g ∧ (∀ i,G.Adj (g i) (g (cycleStep i 1))) ∧
      (∀ i,x≠g i) ∧ (G.induced g).edgeCount=(G.induced f).edgeCount ∧
      ∃ profile ∈ normalized m k,∀ i∈profile,G.Adj x (g i) := by
  classical
  let hit (i : Fin m) := decide (G.Adj x (f i))
  have one : 1≤(List.finRange m).countP hit := by
    rw [Graph.neighbourCountOn_eq_countP] at attaches
    exact positive.trans attaches
  obtain ⟨first,actual⟩ : ∃ i,G.Adj x (f i) := by
    by_contra no
    have zero : (List.finRange m).countP hit=0 := List.countP_eq_zero.mpr
      (fun i _ h=>no ⟨i,of_decide_eq_true h⟩)
    omega
  let rotate (i : Fin m) := cycleStep first i.val
  let g := f ∘ rotate
  have rotInj : Function.Injective rotate := cycleRotation_injective first
  have gInj : Function.Injective g := once.comp rotInj
  have along (i : Fin m) : G.Adj (g i) (g (cycleStep i 1)) := by
    change G.Adj (f (rotate i)) (f (cycleStep first (cycleStep i 1).val))
    rw [rotateNext]
    exact rim _
  have equal : (G.induced g).edgeCount=(G.induced f).edgeCount :=
    (anchorOrder21Fact% Erdos556External.C8OrderTwentyOne.spanning_count) (G.induced f) rotate rotInj
  have rotPerm := (anchorBrandtFact% RamseyC9.spanning_labels_perm) rotate rotInj
  let all := (List.finRange m).filter (fun i=>decide (G.Adj x (g i)))
  have count : all.length=(List.finRange m).countP hit := by
    change ((List.finRange m).filter (fun i=>decide (G.Adj x (g i)))).length=_
    rw [←List.countP_eq_length_filter]
    change (List.finRange m).countP (hit ∘ rotate)=_
    rw [←List.countP_map,rotPerm.countP_eq]
  let zero : Fin m := ⟨0,by omega⟩
  have zeroHit : G.Adj x (g zero) := by
    change G.Adj x (f (cycleStep first 0))
    rw [rotateZero]
    exact actual
  have memZero : zero∈all := List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true zeroHit⟩
  let tail := (all.erase zero).take (k-1)
  let profile := zero::tail
  have sub : tail⊆all.erase zero := (List.take_sublist _ _).subset
  have ndAll : all.Nodup := (List.nodup_finRange _).filter _
  have lenAll : k≤all.length := by
    rw [Graph.neighbourCountOn_eq_countP] at attaches
    change k≤(List.finRange m).countP hit at attaches
    omega
  have backwards : k-1≤(all.erase zero).length := by
    rw [List.length_erase_of_mem memZero]
    omega
  have lenTail : tail.length=k-1 := by simp [tail,Nat.min_eq_left backwards]
  have len : profile.length=k := by simp only [profile,List.length_cons,lenTail];omega
  have sorted : profile.Pairwise (· < ·) := by
    have sortedAll : all.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
    apply List.pairwise_cons.mpr
    refine ⟨?_,((sortedAll.sublist List.erase_sublist).sublist (List.take_sublist _ _))⟩
    intro i mem
    have nz : i≠zero := fun e=>ndAll.not_mem_erase (e ▸ sub mem)
    change 0 < i.val
    by_contra h
    apply nz
    apply Fin.ext
    change i.val=0
    omega
  have required (i : Fin m) (mem : i∈profile) : G.Adj x (g i) := by
    rcases List.mem_cons.mp mem with rfl|inside
    · exact zeroHit
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_erase (sub inside))).2
  have pairs : profile.Pairwise (fun i j=>separated i j=true) := by
    apply List.pairwise_iff_getElem.mpr
    intro a b ia ib hb
    have left := required _ (List.getElem_mem ia)
    have right := required _ (List.getElem_mem ib)
    simp only [separated,Bool.not_eq_true',decide_eq_false_iff_not]
    intro conflict
    rcases conflict with first|second|third|fourth
    · exact (anchorBaseFact% Erdos556External.C8LongestAttachments.noConsecutive)
        G g (by omega) gInj along longest (fun j=>away (rotate j)) _ left (first.symm ▸ right)
    · exact (anchorBaseFact% Erdos556External.C8LongestAttachments.noConsecutive)
        G g (by omega) gInj along longest (fun j=>away (rotate j)) _ right (second.symm ▸ left)
    · exact (anchorBaseFact% Erdos556External.C8LongestAttachments.noSix)
        G g (by omega) gInj along avoid (fun j=>away (rotate j)) _ left (third.symm ▸ right)
    exact (anchorBaseFact% Erdos556External.C8LongestAttachments.noSix)
      G g (by omega) gInj along avoid (fun j=>away (rotate j)) _ right (fourth.symm ▸ left)
  have membership : profile∈normalized m k := by
    have zeroPos : 0<((List.finRange m).take 1).length := by simp [List.length_take];omega
    have atZero : ((List.finRange m).take 1)[0]'zeroPos=zero := by
      apply Fin.ext
      simp [List.getElem_take,zero]
    have zeroMem : zero∈(List.finRange m).take 1 := atZero ▸ List.getElem_mem zeroPos
    have tailAbove (i : Fin m) (mem : i∈tail) : 1 ≤ i.val := (List.pairwise_cons.mp sorted).1 i mem
    have tailInside : tail∈increasing m (k-1) 1 := by
      simpa only [lenTail] using covered tail 1 tailAbove (List.pairwise_cons.mp sorted).2
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr
      ⟨zero,zeroMem,List.mem_map.mpr ⟨tail,tailInside,rfl⟩⟩,decide_eq_true pairs⟩
  exact ⟨g,gInj,along,fun j=>away (rotate j),equal,profile,membership,required⟩

abbrev Data (m : Nat) := List (List (Fin m) × List (Record m))

def viable {m : Nat} (rows : List (Row m)) (limit : Nat) (profile : List (Fin m))
    (records : List (Record m)) : Prop :=
  (edgePairs m).countP C8RimCover.rim+
      (rows.countP (fun row=>!(row.1.all (absentChord profile records))))≤limit

instance {m : Nat} (rows : List (Row m)) (limit : Nat) (profile : List (Fin m))
    (records : List (Record m)) : Decidable (viable rows limit profile records) := by
  unfold viable
  infer_instance

def lookup {m : Nat} (rows : List (Row m)) (limit : Nat) (data : Data m) (profile : List (Fin m)) : Bool :=
  data.any (fun entry=>if entry.1==profile then decide (viable rows limit profile entry.2) else false)

def validate {m : Nat} (rows : List (Row m)) (limit k : Nat) (data : Data m) : Bool :=
  (normalized m k).all (lookup rows limit data)

theorem certified {n m k original limit : Nat} (G : Graph n) (f : Fin m → Fin n)
    (lo : 9≤m) (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    (x : Fin n) (away : ∀ i,x≠f i) (positive : 1≤k) (attaches : k≤G.neighbourCountOn f x)
    (rows : List (Row m)) (baseline : C8RimCover.check rows original) (data : Data m)
    (check : validate rows limit k data=true) :
    (G.induced f).edgeCount≤limit := by
  obtain ⟨g,inj,edges,off,eq,profile,mem,hit⟩ :=
    choose_profile G f lo once rim longest avoid x away positive attaches
  have pays := List.all_eq_true.mp check profile mem
  obtain ⟨entry,_,complete⟩ := List.any_eq_true.mp pays
  have room : viable rows limit profile entry.2 := by
    split at complete
    · exact of_decide_eq_true complete
    contradiction
  rw [← eq]
  exact C8AnchorChord.edge_cap G g (by omega) inj edges avoid x off profile hit entry.2 rows baseline room

#print axioms certified
end Erdos556External.C8AnchorProfile
