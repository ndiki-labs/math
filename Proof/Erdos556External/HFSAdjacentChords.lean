module
public meta import Lean.PrivateName
import all Erdos556External.StrictQuarterCycles
import Lean

/-! Private necessary support for the composed HFS predecessor recruitment.
Haggkvist-Faudree-Schelp 1981, lemma3, printed page39. Actual cyclic edges
are forced from the actual adjacent degrees, not supplied as witnesses.
DRAFT until kernel checks. No standalone helper admission is planned. -/
namespace Erdos556External.HFSAdjacentChords
open RamseyC9 ExteriorBlockReduction
open scoped Classical
set_option autoImplicit false

macro "bondyFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.BondyDegreeCount name.getId))

private theorem count_one_missing {n : Nat} (f : Fin n → Bool) (a : Fin n)
    (absent : f a=false) : (List.finRange n).countP f+1≤n := by
  let kept := (List.finRange n).filter f
  have fresh : a∉kept := by simp [kept,absent]
  have distinct : (a::kept).Nodup := List.nodup_cons.mpr
    ⟨fresh,(List.nodup_finRange n).filter _⟩
  have bound := distinct.length_le_of_subset
    (show a::kept⊆List.finRange n from fun _ _=>List.mem_finRange _)
  simpa only [List.length_cons,List.length_finRange,kept,←List.countP_eq_length_filter,
    Nat.add_comm] using bound

private theorem count_two_missing {n : Nat} (f : Fin n → Bool) (a b : Fin n)
    (different : a≠b) (absentA : f a=false) (absentB : f b=false) :
    (List.finRange n).countP f+2≤n := by
  let kept := (List.finRange n).filter f
  have freshA : a∉kept := by simp [kept,absentA]
  have freshB : b∉kept := by simp [kept,absentB]
  have distinct : (a::b::kept).Nodup := List.nodup_cons.mpr
    ⟨by simp [different,freshA],List.nodup_cons.mpr
      ⟨freshB,(List.nodup_finRange n).filter _⟩⟩
  have bound := distinct.length_le_of_subset
    (show a::b::kept⊆List.finRange n from fun _ _=>List.mem_finRange _)
  simpa only [List.length_cons,List.length_finRange,kept,←List.countP_eq_length_filter,
    Nat.add_assoc] using bound

private theorem no_two_jump {n : Nat} (G : Graph n) (six : 6≤n)
    (cycle : Fin n → Fin n) (distinct : Function.Injective cycle)
    (rim : ∀ j,G.Adj (cycle j) (cycle (cycleStep j 1)))
    (avoid : ¬ContainsExact G (n-1)) (a : Fin n) :
    ¬G.Adj (cycle a) (cycle (cycleStep a 2)) := by
  intro edge
  let P := G.path_along_cycle cycle distinct rim (cycleStep a 2) (l:=n-2) (by omega)
  have back : cycleStep (cycleStep a 2) (n-2)=a := by
    rw [cycleStep_add,show 2+(n-2)=n by omega,cycleStep_period]
  have close : G.Adj (cycle (cycleStep (cycleStep a 2) (n-2))) (cycle (cycleStep a 2)) := by
    rw [back]
    exact edge
  have witness : ContainsExact G (n-2+1) :=
    ⟨P.vertex,P.injective,G.cycle_embedding_of_closed_path P close⟩
  exact avoid (by simpa only [show n-2+1=n-1 by omega] using witness)

theorem adjacent_chords {n : Nat} (G : Graph n) (six : 6≤n)
    (rim : ∀ j,G.Adj j (cycleStep j 1)) (avoid : ¬ContainsExact G (n-1))
    (start : Fin n) :
    let rot := fun j : Fin n => cycleStep start j.val
    let last : Fin n := ⟨n-1,by omega⟩
    let zero : Fin n := ⟨0,by omega⟩
    let off : Fin n := ⟨n-4,by omega⟩
    let three : Fin n := ⟨3,by omega⟩
    let total := G.degreeIn (List.finRange n) (rot last)+G.degreeIn (List.finRange n) (rot zero)
    total≤n ∧
      (n≤total → G.Adj (rot last) (rot off) ∧ G.Adj (rot zero) (rot three)) ∧
      (n-1≤total → G.Adj (rot last) (rot off) ∨ G.Adj (rot zero) (rot three)) := by
  classical
  dsimp only
  let rot := fun j : Fin n => cycleStep start j.val
  let last : Fin n := ⟨n-1,by omega⟩
  let zero : Fin n := ⟨0,by omega⟩
  let one : Fin n := ⟨1,by omega⟩
  let two : Fin n := ⟨2,by omega⟩
  let three : Fin n := ⟨3,by omega⟩
  let off : Fin n := ⟨n-4,by omega⟩
  let backTwo : Fin n := ⟨n-2,by omega⟩
  have injective : Function.Injective rot := cycleRotation_injective start
  have rotatedRim : ∀ j,G.Adj (rot j) (rot (cycleStep j 1)) := by
    intro j
    have same : cycleStep (cycleStep start j.val) 1=cycleStep start (cycleStep j 1).val := by
      apply Fin.ext
      change ((start.val+j.val)%n+1)%n=(start.val+(j.val+1)%n)%n
      rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]
    simpa only [rot,same] using rim (cycleStep start j.val)
  let p := fun j=>decide (G.Adj (rot last) (rot j))
  let q := fun j=>decide (G.Adj (rot zero) (rot (cycleStep j 2)))
  let both := fun j=>p j || q j
  have apart : ∀ j,¬(p j=true ∧ q j=true) := by
    intro j present
    exact avoid (BondyShortening.two_chord_shortening G (by omega) rot injective rotatedRim j
      (of_decide_eq_true present.1) (of_decide_eq_true present.2))
  have count := (bondyFact% Erdos556External.BondyDegreeCount.count_or) (List.finRange n) p q apart
  change (List.finRange n).countP p+(List.finRange n).countP q=(List.finRange n).countP both at count
  have left := ((bondyFact% Erdos556External.BondyDegreeCount.labels_perm) rot injective).countP_eq
    (fun v=>decide (G.Adj (rot last) v))
  have right := ((bondyFact% Erdos556External.BondyDegreeCount.labels_perm)
    (fun j=>rot (cycleStep j 2))
    (injective.comp ((bondyFact% Erdos556External.BondyDegreeCount.shift_injective) two))).countP_eq
    (fun v=>decide (G.Adj (rot zero) v))
  simp only [List.countP_map] at left right
  change (List.finRange n).countP p=G.degreeIn (List.finRange n) (rot last) at left
  change (List.finRange n).countP q=G.degreeIn (List.finRange n) (rot zero) at right
  have totalCount : G.degreeIn (List.finRange n) (rot last)+G.degreeIn (List.finRange n) (rot zero)=
      (List.finRange n).countP both := by omega
  have lastStep : cycleStep last 2=one := by
    apply Fin.ext
    change (n-1+2)%n=1
    rw [show n-1+2=1+n by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have backStep : cycleStep backTwo 2=zero := by
    apply Fin.ext
    change (n-2+2)%n=0
    rw [Nat.sub_add_cancel (by omega : 2≤n),Nat.mod_self]
  have offStep : cycleStep off 2=backTwo := by
    apply Fin.ext
    change (n-4+2)%n=n-2
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have oneStep : cycleStep one 2=three := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by omega : 3<n)
  have noLastOne : ¬G.Adj (rot last) (rot one) := by
    simpa only [lastStep] using no_two_jump G six rot injective rotatedRim avoid last
  have noZeroBack : ¬G.Adj (rot zero) (rot backTwo) := by
    intro edge
    apply no_two_jump G six rot injective rotatedRim avoid backTwo
    simpa only [backStep] using G.symmetric edge
  have pOne : p one=false := by simp [p,noLastOne]
  have qOff : q off=false := by simp [q,offStep,noZeroBack]
  have distinctPositions : one≠off := by
    intro same
    have values:=congrArg Fin.val same
    change 1=n-4 at values
    omega
  rw [totalCount]
  change (List.finRange n).countP both≤n ∧
    (n≤(List.finRange n).countP both → G.Adj (rot last) (rot off) ∧ G.Adj (rot zero) (rot three)) ∧
    (n-1≤(List.finRange n).countP both → G.Adj (rot last) (rot off) ∨ G.Adj (rot zero) (rot three))
  refine ⟨by simpa only [List.length_finRange] using List.countP_le_length (l:=List.finRange n) (p:=both),?_,?_⟩
  · intro full
    constructor
    · by_contra missing
      have offMissing : both off=false := by simp [both,p,qOff,missing]
      have bound:=count_one_missing both off offMissing
      omega
    · by_contra missing
      have oneMissing : both one=false := by simp [both,q,pOne,oneStep,missing]
      have bound:=count_one_missing both one oneMissing
      omega
  · intro almost
    by_contra missing
    have absent := not_or.mp missing
    have offMissing : both off=false := by simp [both,p,qOff,absent.1]
    have oneMissing : both one=false := by simp [both,q,pOne,oneStep,absent.2]
    have bound:=count_two_missing both one off distinctPositions oneMissing offMissing
    omega

#check adjacent_chords
#print axioms adjacent_chords
end Erdos556External.HFSAdjacentChords
