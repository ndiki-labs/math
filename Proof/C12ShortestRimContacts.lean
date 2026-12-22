module
import all C12RimSplice
import all C12SkeletonProfiles

/-! Christian Hissibini, private. A shortest cycle of order at least
twelve puts exact cyclic-distance constraints on chords and spokes. -/
namespace Erdos556External.C12ShortestRimContacts

open RamseyC12 C12RostaFrame C12RostaRed C12RimSplice C12ShortCircumference
open C12SkeletonProfiles
open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def offset {k : Nat} (x y : Fin k) : Fin k :=
  ⟨if x.val≤y.val then y.val-x.val else k+y.val-x.val,by split_ifs <;> omega⟩

private theorem rotate_cycle {k : Nat} (x y : Fin k) : cycleStep x (offset x y).val=y := by
  apply Fin.ext
  change (x.val+(offset x y).val)%k=y.val
  by_cases order : x.val≤y.val
  · have value : (offset x y).val=y.val-x.val := ite_eq_left order
    rw [value,show x.val+(y.val-x.val)=y.val by omega,Nat.mod_eq_of_lt y.isLt]
  have value : (offset x y).val=k+y.val-x.val := ite_eq_right order
  rw [value,show x.val+(k+y.val-x.val)=y.val+k by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt y.isLt]

private theorem offset_once {k : Nat} (x : Fin k) : Function.Injective (offset x) := by
  intro b c equal
  simpa only [rotate_cycle] using congrArg (fun i : Fin k=>cycleStep x i.val) equal

private theorem turn {k : Nat} (a b c : Fin k) : offset (offset a b) (offset a c)=offset b c := by
  apply Fin.ext
  simp only [offset]
  split_ifs <;> omega

private theorem offset_same {k : Nat} (a : Fin k) : (offset a a).val=0 := by simp [offset]

private theorem offset_zero {k : Nat} (a b : Fin k) (eq : (offset a b).val=0) : a=b := by
  simp only [offset] at eq
  split_ifs at eq <;> (apply Fin.ext;omega)

def banned {k : Nat} (weight : Nat) (a b : Fin k) : Bool :=
  let d := (offset a b).val
  decide ((12 ≤ d+weight ∧ d+weight<k) ∨
    (0<d ∧ 12 ≤ k-d+weight ∧ k-d+weight<k))

def allowedChordsAt {k : Nat} (zero : 0<k) : Finset (Fin k) :=
  Finset.univ.filter (fun d=>d.val≠0 ∧ banned 1 ⟨0,zero⟩ d=false)

def rimCap (k : Nat) : Nat := 2+(21-k)
def spokeCap (k : Nat) : Nat := if k=15 then 5 else if k=16 then 4 else 3

private theorem chord_table : ∀ k : Fin 36,∀ large : 16≤k.val,
    (allowedChordsAt (show 0<k.val from by omega)).card ≤ rimCap k.val := by decide +kernel

private def anchor_pool {k : Nat} (zero : 0<k) : List (Fin k) :=
  (List.finRange k).filter (fun i=>banned 2 ⟨0,zero⟩ i==false)

private theorem spoke_table : ∀ k : Fin 36,∀ large : 15≤k.val,
    (enumerate (banned 2) (anchor_pool (show 0<k.val from by omega))).all
      (fun A=>decide (A.card≤spokeCap k.val))=true := by decide +kernel

theorem closed_by_chord {n k d : Nat} (G : Graph n) (r : Rim G k) (fit : d<k)
    (a : Fin k) (link : G.adj (r.vertices (cycleStep a d)) (r.vertices a)=true) :
    G.ContainsCycle (d+1) := by
  let H := relation G
  have real (i : Fin k) : H.Adj (r.vertices i) (r.vertices (cycleStep i 1)) := r.follows _ _ rfl
  let p := H.path_along_cycle (l:=d) r.vertices r.vertices.injective real a fit
  exact (exact_iff G).mp ⟨p.vertex,p.injective,H.cycle_embedding_of_closed_path p link⟩

theorem chord_row {n k : Nat} (G : Graph n) (r : Rim G k) (lo : 16≤k) (hi : k≤35)
    (missing : ∀ j,12≤j → j<k → ¬G.ContainsCycle j) (a : Fin k) :
    (touches r (r.vertices a)).card≤rimCap k := by
  let R := (touches r (r.vertices a)).map ⟨offset a,offset_once a⟩
  have subset : R⊆allowedChordsAt (by omega : 0<k) := by
    intro d hd
    obtain ⟨b,hb,eq⟩ := Finset.mem_map.mp hd
    change offset a b=d at eq
    have reverse : G.adj (r.vertices b) (r.vertices a)=true := (touches_iff r _ b).mp hb
    have dir : cycleStep a d.val=b := by rw [←eq,rotate_cycle]
    have nonzero : d.val≠0 := by
      intro z
      have same := offset_zero a b (by rwa [eq])
      have loop : G.adj (r.vertices a) (r.vertices a)=true := by rwa [←same] at reverse
      exact Bool.false_ne_true ((G.loopless _).symm.trans loop)
    have opposite := shift_reverse a b d.isLt.le dir.symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,nonzero,?_⟩
    have distance : (offset (⟨0,by omega⟩ : Fin k) d).val=d.val := by simp [offset]
    unfold banned
    rw [distance]
    apply decide_eq_false
    rintro (⟨long,less⟩ | ⟨positive,long,less⟩)
    · apply missing _ long less
      exact closed_by_chord G r d.isLt a (by rwa [dir])
    apply missing _ long less
    apply closed_by_chord G r (by omega : k-d.val<k) b
    rw [←opposite]
    exact (G.symm (r.vertices a) (r.vertices b)).trans reverse
  have bound := (Finset.card_le_card subset).trans (chord_table ⟨k,by omega⟩ lo)
  simpa only [R,Finset.card_map] using bound

theorem spoke_row {n k : Nat} (G : Graph n) (r : Rim G k) (lo : 15≤k) (hi : k≤35)
    (missing : ∀ j,12≤j → j<k → ¬G.ContainsCycle j) (x : Fin n) (fresh : outside r x) :
    (touches r x).card≤spokeCap k := by
  let A := touches r x
  by_cases empty : A=∅
  · change A.card≤spokeCap k
    simp [empty]
  obtain ⟨a,inA⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  let R := A.map ⟨offset a,offset_once a⟩
  have zero : 0<k := by omega
  have compatibleA : compatible (banned 2) A A := by
    intro b hb c hc
    let d := offset b c
    have dir : cycleStep b d.val=c := rotate_cycle b c
    have opposite := shift_reverse b c d.isLt.le dir.symm
    apply decide_eq_false
    rintro (⟨long,less⟩ | ⟨positive,long,less⟩)
    · exact missing _ long less (addOne G r d.isLt x fresh b hb (dir.symm ▸ hc))
    exact missing _ long less (addOne G r (by omega : k-d.val<k) x fresh c hc (opposite ▸ hb))
  have first : (⟨0,zero⟩ : Fin k)∈R := by
    exact Finset.mem_map.mpr ⟨a,inA,Fin.ext (offset_same a)⟩
  have compatibleR : compatible (banned 2) R R := by
    intro i hi j hj
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨c,hc,rfl⟩ := Finset.mem_map.mp hj
    change banned 2 (offset a b) (offset a c)=false
    unfold banned
    rw [turn]
    exact compatibleA b hb c hc
  have within : ∀ i∈R,i∈anchor_pool zero := by
    intro i hi
    exact List.mem_filter.mpr ⟨List.mem_finRange _,by simp [compatibleR _ first i hi]⟩
  have record := recognizes (banned 2) _ R within compatibleR
  have result := of_decide_eq_true (List.all_eq_true.mp (spoke_table ⟨k,by omega⟩ lo) R record)
  simpa only [R,Finset.card_map] using result

#print axioms chord_row
#print axioms spoke_row

end Erdos556External.C12ShortestRimContacts
