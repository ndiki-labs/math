module
import all Erdos556External.NucleusCutPaths
import all Erdos556External.NucleusBranchingWitnesses
import all Erdos556External.FreshChainClosure
import all Erdos556External.CleanedBluePalette

/-! Private #556, Christian Hissibini. Actual nucleus witness contacts:
green cannot meet both cliques; after the exceptional red double-brancher
is removed, recruit an almost-red side and m-2 distinct green contacts on
the other side. No type or contact list supplied. Candidate support only.
-/
namespace Erdos556External.NucleusWitnessTypes
open RamseyC9 Erdos556External.CompleteCutPaths NucleusBranchingWitnesses
set_option autoImplicit false

theorem cycle_from_green_on_both_sides {N m : Nat} (three : 3≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (green : Fin 3) (P Q : Fin m → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,colour (P i) (Q j)=green)
    (w : Fin N) (awayP : ∀ i,w≠P i) (awayQ : ∀ i,w≠Q i)
    (p q : Fin m) (first : colour w (P p)=green) (last : colour w (Q q)=green) :
    Erdos556.MonochromaticCycle (2*m+1) colour := by
  let G := colourGraph colour symmetric green
  obtain ⟨path,within⟩ := NucleusCutPaths.opposite_sides (d:=m-1) G (by omega) (by omega) (by omega)
    P Q pDistinct qDistinct apart (fun i j => ⟨apart i j,cut i j⟩) p q
  have avoid : ∀ i : Fin 1,∀ k,w≠path.vertex k := by
    intro i k equal
    rcases within k with ⟨j,atP⟩ | ⟨j,atQ⟩
    · exact awayP j (equal.trans atP)
    · exact awayQ j (equal.trans atQ)
  have injective : Function.Injective (fun _ : Fin 1 => w) := by
    intro i j _
    exact Fin.ext (show i.val=j.val by have := i.isLt;have := j.isLt;omega)
  have actual := FreshChainClosure.cycle_by_adjoining_fresh_chain G path (by omega) (t:=1) (by decide)
    (fun _ => w) injective avoid (G.symmetric ⟨awayQ q,last⟩)
    (fun i => Fin.elim0 i) ⟨awayP p,first⟩
  have length : 2*(m-1)+1+1+1=2*m+1 := by omega
  rw [length] at actual
  obtain ⟨vertices,distinct,edges⟩ := actual
  exact ⟨vertices,distinct,green,fun i => (edges i).2⟩

private theorem two_good_of_one_bad {m : Nat} (three : 3≤m) (good : Fin m → Prop)
    (uniqueBad : ∀ i j,¬good i → ¬good j → i=j) :
    ∃ i j : Fin m,i≠j ∧ good i ∧ good j := by
  have goodAway (excluded : Fin m) : ∃ i,i≠excluded ∧ good i := by
    obtain ⟨pick,distinct,fresh⟩ := choose_indices (s:=2) [excluded] (by simpa using three)
    by_cases first : good (pick 0)
    · exact ⟨pick 0,(by simpa using fresh 0),first⟩
    · have last : good (pick 1) := by
        apply Classical.byContradiction
        intro missing
        exact (by decide : (0 : Fin 2)≠1) (distinct (uniqueBad _ _ first missing))
      exact ⟨pick 1,(by simpa using fresh 1),last⟩
  obtain ⟨i,_,first⟩ := goodAway ⟨0,by omega⟩
  obtain ⟨j,different,last⟩ := goodAway i
  exact ⟨i,j,Ne.symm different,first,last⟩

private theorem list_length_one {α : Type} (xs : List α) (distinct : xs.Nodup)
    (unique : ∀ x∈xs,∀ y∈xs,x=y) : xs.length≤1 := by
  cases xs with
  | nil => simp
  | cons x rest =>
    cases rest with
    | nil => simp
    | cons y rest =>
      have same := unique x (by simp) y (by simp)
      have notMember := (List.nodup_cons.mp distinct).1
      exact False.elim (notMember (by rw [same];simp))

theorem green_contacts_from_two_exception_colours {N m : Nat} (two : 2≤m)
    (colour : Erdos556.EdgeColouring N) (red green blue : Fin 3)
    (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (R : Fin m → Fin N) (w : Fin N)
    (redUnique : ∀ i j,colour w (R i)=red → colour w (R j)=red → i=j)
    (blueUnique : ∀ i j,colour w (R i)=blue → colour w (R j)=blue → i=j) :
    ∃ pick : Fin (m-2) → Fin m,Function.Injective pick ∧ ∀ i,colour w (R (pick i))=green := by
  classical
  let reds := (List.finRange m).filter (fun i => decide (colour w (R i)=red))
  let blues := (List.finRange m).filter (fun i => decide (colour w (R i)=blue))
  have redCount : reds.length≤1 := list_length_one reds ((List.nodup_finRange _).filter _) (by
    intro i hi j hj
    exact redUnique i j (of_decide_eq_true (List.mem_filter.mp hi).2)
      (of_decide_eq_true (List.mem_filter.mp hj).2))
  have blueCount : blues.length≤1 := list_length_one blues ((List.nodup_finRange _).filter _) (by
    intro i hi j hj
    exact blueUnique i j (of_decide_eq_true (List.mem_filter.mp hi).2)
      (of_decide_eq_true (List.mem_filter.mp hj).2))
  obtain ⟨pick,distinct,fresh⟩ := choose_indices (s:=m-2) (reds++blues) (by
    simp only [List.length_append];omega)
  refine ⟨pick,distinct,?_⟩
  intro i
  have notRed : colour w (R (pick i))≠red := by
    intro redEdge
    exact fresh i (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true redEdge⟩))
  have notBlue : colour w (R (pick i))≠blue := by
    intro blueEdge
    exact fresh i (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true blueEdge⟩))
  exact (CleanedBluePalette.remaining_two_colours red green blue _ rg rb gb notBlue).resolve_left notRed

theorem contacts_on_green_free_first {N m : Nat} (three : 3≤m)
    (colour : Erdos556.EdgeColouring N) (red green blue : Fin 3)
    (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (P Q : Fin m → Fin N) (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (w : Fin N) (noGreen : ∀ i,colour w (P i)≠green)
    (oneBlue : ∀ u v,InCut P Q u → InCut P Q v → colour w u=blue → colour w v=blue → u=v)
    (noBranch : ¬DoubleBranching colour red P Q w) :
    (∀ i j,colour w (P i)≠red → colour w (P j)≠red → i=j) ∧
      TwoContacts colour red P w ∧
      ∃ pick : Fin (m-2) → Fin m,Function.Injective pick ∧ ∀ i,colour w (Q (pick i))=green := by
  have redExcept : ∀ i j,colour w (P i)≠red → colour w (P j)≠red → i=j := by
    intro i j badI badJ
    have blueI := (CleanedBluePalette.remaining_two_colours red blue green _ rb rg (Ne.symm gb)
      (noGreen i)).resolve_left badI
    have blueJ := (CleanedBluePalette.remaining_two_colours red blue green _ rb rg (Ne.symm gb)
      (noGreen j)).resolve_left badJ
    exact pDistinct (oneBlue _ _ (Or.inl ⟨i,rfl⟩) (Or.inl ⟨j,rfl⟩) blueI blueJ)
  have ownContacts : TwoContacts colour red P w := two_good_of_one_bad three _ redExcept
  have redOther : ∀ i j,colour w (Q i)=red → colour w (Q j)=red → i=j := by
    intro i j redI redJ
    apply Classical.byContradiction
    intro different
    exact noBranch ⟨ownContacts,i,j,different,redI,redJ⟩
  have blueOther : ∀ i j,colour w (Q i)=blue → colour w (Q j)=blue → i=j := by
    intro i j blueI blueJ
    exact qDistinct (oneBlue _ _ (Or.inr ⟨i,rfl⟩) (Or.inr ⟨j,rfl⟩) blueI blueJ)
  exact ⟨redExcept,ownContacts,green_contacts_from_two_exception_colours (by omega)
    colour red green blue rg rb gb Q w redOther blueOther⟩

def own {N m : Nat} (P Q : Fin m → Fin N) (side : Bool) : Fin m → Fin N := if side then Q else P
def other {N m : Nat} (P Q : Fin m → Fin N) (side : Bool) : Fin m → Fin N := if side then P else Q

def ContactType {N m : Nat} (colour : Erdos556.EdgeColouring N) (red green : Fin 3)
    (P Q : Fin m → Fin N) (w : Fin N) (side : Bool) : Prop :=
  (∀ i,colour w (own P Q side i)≠green) ∧
    (∀ i j,colour w (own P Q side i)≠red → colour w (own P Q side j)≠red → i=j) ∧
    TwoContacts colour red (own P Q side) w ∧
    ∃ pick : Fin (m-2) → Fin m,Function.Injective pick ∧
      ∀ i,colour w (other P Q side (pick i))=green

theorem recruit_actual_contact_type {N m : Nat} (three : 3≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (P Q : Fin m → Fin N) (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,colour (P i) (Q j)=green)
    (w : Fin N) (awayP : ∀ i,w≠P i) (awayQ : ∀ i,w≠Q i)
    (oneBlue : ∀ u v,InCut P Q u → InCut P Q v → colour w u=blue → colour w v=blue → u=v)
    (noBranch : ¬DoubleBranching colour red P Q w)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m+1) colour) :
    ∃ side : Bool,ContactType colour red green P Q w side := by
  by_cases greenFirst : ∃ p,colour w (P p)=green
  · obtain ⟨p,edge⟩ := greenFirst
    have noGreen : ∀ q,colour w (Q q)≠green := by
      intro q last
      exact cycleFree (cycle_from_green_on_both_sides three colour symmetric green P Q
        pDistinct qDistinct apart cut w awayP awayQ p q edge last)
    have contacts := contacts_on_green_free_first three colour red green blue rg rb gb Q P
      qDistinct pDistinct w noGreen
      (fun u v hu hv => oneBlue u v hu.symm hv.symm)
      (fun branch => noBranch ⟨branch.2,branch.1⟩)
    exact ⟨true,noGreen,contacts⟩
  · have noGreen : ∀ p,colour w (P p)≠green := fun p edge => greenFirst ⟨p,edge⟩
    have contacts := contacts_on_green_free_first three colour red green blue rg rb gb P Q
      pDistinct qDistinct w noGreen oneBlue noBranch
    exact ⟨false,noGreen,contacts⟩

#check recruit_actual_contact_type
end Erdos556External.NucleusWitnessTypes
