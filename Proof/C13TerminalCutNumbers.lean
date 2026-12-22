module
import Lean

/-! Christian Hissibini, private. Scalar check behind the terminal-cut
subcases of C13-MAILLES7-5-COUPES. Each cross-cycle charge uses the
one-sided attachment bound on the earlier removed cycle. -/
namespace Erdos556External.C13TerminalCutNumbers
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def chooseTwo (n : Nat) : Nat := n*(n-1)/2

def floorAt (b : Nat) : Nat := 392-chooseTwo (50-b)

structure Frame where
  left : Nat
  edges : Nat
  removed : List Nat

def step (f : Frame) (g : Nat) : Frame :=
  ⟨f.left-g,f.edges-g-2*(f.left-g),f.removed++[g]⟩

def nextAllowed (f : Frame) (g : Nat) : Bool :=
  decide (5≤g ∧ g≤f.left ∧ g%2=1 ∧ g≠13 ∧ f.edges≤2*f.left-g+(f.left-g)*(f.left-g)/4) &&
    f.removed.all (fun last=>decide (last≤g))

private def more (f : Frame) : List Frame :=
  ((List.range (f.left+1)).filter (nextAllowed f)).map (step f)

def reachable (depth : Nat) (frames : List Frame) : List Frame :=
  match depth with
  | 0 => frames
  | d+1 => reachable d (frames++frames.flatMap more)

theorem reach (f : Frame) (fs : List Frame) (d : Nat) (member : f∈fs) :
    f∈reachable d fs := by
  induction d generalizing fs with
  | zero => exact member
  | succ d ih =>
    exact ih (fs++fs.flatMap more) (List.mem_append.mpr (.inl member))

theorem move (f : Frame) (fs : List Frame) (d : Nat) (g : Nat)
    (member : f∈fs) (allowed : nextAllowed f g=true) (fit : g≤f.left) :
    step f g∈reachable (d+1) fs := by
  change step f g∈reachable d (fs++fs.flatMap more)
  apply reach
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨f,member,?_⟩
  exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),allowed⟩,rfl⟩

theorem extend (f : Frame) (fs : List Frame) (d g : Nat)
    (member : f∈reachable d fs) (allowed : nextAllowed f g=true) (fit : g≤f.left) :
    step f g∈reachable (d+1) fs := by
  induction d generalizing fs with
  | zero => exact move f fs 0 g member allowed fit
  | succ d ih =>
    change f∈reachable d (fs++fs.flatMap more) at member
    change step f g∈reachable (d+1) (fs++fs.flatMap more)
    exact ih (fs++fs.flatMap more) member

theorem retain (f : Frame) (fs : List Frame) (d : Nat) (member : f∈reachable d fs) :
    f∈reachable (d+1) fs := by
  induction d generalizing fs with
  | zero => exact reach f fs 1 member
  | succ d ih =>
    change f∈reachable d (fs++fs.flatMap more) at member
    change f∈reachable (d+1) (fs++fs.flatMap more)
    exact ih (fs++fs.flatMap more) member

theorem fill (f : Frame) (fs : List Frame) (d e : Nat) (member : f∈reachable d fs) :
    f∈reachable (d+e) fs := by
  induction e with
  | zero => exact member
  | succ e ih => exact retain f fs (d+e) ih

def degreeFloor (cycles : List Nat) (size : Nat) : Nat :=
  if cycles.length=1 then 8 else size/2+1

def lossBound (cycles : List Nat) (size : Nat) : Nat :=
  if cycles.length=1 then min ((size-5)/2) 6 else (size-5)/2

def stableNeed (cycles : List Nat) : Nat :=
  let remaining := (cycles.map (fun g=>g-2)).sum
  max ((cycles.foldl max 0 - 1)/2)
    (if 21≤remaining then 6 else if 15≤remaining then 5 else
      if 10≤remaining then 4 else if 6≤remaining then 3 else
        if 3≤remaining then 2 else 1)

def crossCycles : List Nat→Nat
  | [] => 0
  | _::later => (later.map (fun h=>2*h)).sum+crossCycles later

def twoDebts (f : Frame) (a b p q : Nat) : Nat :=
  let da := p*(b-degreeFloor f.removed b+1)
  let db := q*(a-degreeFloor f.removed a+1)
  max (max da db) (da+db-p*q)

def totalCap (f : Frame) (a b p q : Nat) : Nat :=
  let cut := a+b+p+q+(if a-p=1 then 1 else 0)+(if b-q=1 then 1 else 0)
  a*b-twoDebts f a b p q+f.removed.sum+crossCycles f.removed+f.removed.length*cut

def sideCheck (f : Frame) (a b : Nat) : Bool :=
  let defects := a*b-f.edges
  let m := lossBound f.removed b
  let k := lossBound f.removed a
  f.removed.all (fun g=>decide (5≤g ∧ g≤11)) &&
  decide (f.edges>0 ∧ 5≤a ∧ 5≤b ∧ 6+defects/(m+1)≤a ∧ 6+defects/(k+1)≤b ∧
      m+2≤degreeFloor f.removed b ∧ k+2≤degreeFloor f.removed a ∧
      degreeFloor f.removed b≤b ∧ degreeFloor f.removed a≤a)

private def markedCharge (f : Frame) (a b n : Nat) : Bool :=
  (List.range (a+1)).all (fun p=>
    (List.range (b+1)).all (fun q=>
      decide (20<a-p+stableNeed f.removed ∨
        20<b-q+stableNeed f.removed ∨
        a*b-f.edges<twoDebts f a b p q ∨ totalCap f a b p q<floorAt n)))

def checkFrame (f : Frame) (n : Nat) : Bool :=
  (List.range 21).all (fun a=>
    let b := f.left-a
    if a+b=f.left ∧ a≤b ∧ b≤20 ∧ f.edges≤a*b then
      sideCheck f a b && markedCharge f a b n
    else true)

private def frames (n g : Nat) : List Frame :=
  reachable 3 [step ⟨n,floorAt n,[]⟩ g]

private def checks (n g : Nat) : Bool :=
  (frames n g).all (fun f=>checkFrame f n) &&
  (reachable 4 [step ⟨n,floorAt n,[]⟩ g]).all (fun f=>decide (f.removed.length≤3))

private theorem n37 : checks 37 5=true := by decide +kernel
private theorem n38 : checks 38 5=true := by decide +kernel
private theorem n39 : checks 39 5=true := by decide +kernel
private theorem n40 : checks 40 5=true := by decide +kernel
private theorem n41 : checks 41 7=true := by decide +kernel
private theorem n42 : checks 42 7=true := by decide +kernel
private theorem n43 : checks 43 7=true := by decide +kernel
private theorem n44 : checks 44 7=true := by decide +kernel
private theorem n45 : checks 45 7=true := by decide +kernel
private theorem n46 : checks 46 7=true := by decide +kernel
private theorem n47 : checks 47 7=true := by decide +kernel
private theorem n48 : checks 48 7=true := by decide +kernel
private theorem n49 : checks 49 7=true := by decide +kernel

private theorem across (n g : Nat)
    (domain : (g=5 ∧ 37≤n ∧ n≤40) ∨ (g=7 ∧ 41≤n ∧ n≤49)) : checks n g=true := by
  rcases domain with ⟨rfl,lo,hi⟩|⟨rfl,lo,hi⟩
  · have cases : n=37 ∨ n=38 ∨ n=39 ∨ n=40 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact n37
    · exact n38
    · exact n39
    exact n40
  have cases : n=41 ∨ n=42 ∨ n=43 ∨ n=44 ∨ n=45 ∨ n=46 ∨ n=47 ∨ n=48 ∨ n=49 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n41
  · exact n42
  · exact n43
  · exact n44
  · exact n45
  · exact n46
  · exact n47
  · exact n48
  exact n49

theorem depth (n g : Nat) (domain : (g=5 ∧ 37≤n ∧ n≤40) ∨ (g=7 ∧ 41≤n ∧ n≤49))
    (f : Frame) (seen : f∈reachable 4 [step ⟨n,floorAt n,[]⟩ g]) :
    f.removed.length≤3 := by
  have exams := (Bool.and_eq_true_iff.mp (across n g domain)).2
  exact of_decide_eq_true (List.all_eq_true.mp exams f seen)

theorem terminal (n g : Nat) (domain : (g=5 ∧ 37≤n ∧ n≤40) ∨ (g=7 ∧ 41≤n ∧ n≤49))
    (f : Frame) (seen : f∈reachable 3 [step ⟨n,floorAt n,[]⟩ g])
    (a b : Nat) (sizes : a+b=f.left) (ordered : a≤b) (small : b≤20) (dense : f.edges≤a*b) :
    sideCheck f a b=true ∧
    ∀ p q, p≤a → q≤b → a-p+stableNeed f.removed≤20 → b-q+stableNeed f.removed≤20 →
      twoDebts f a b p q≤a*b-f.edges → totalCap f a b p q<floorAt n := by
  have exams := (Bool.and_eq_true_iff.mp (across n g domain)).1
  have elected := List.all_eq_true.mp exams f seen
  have aOK : a∈List.range 21 := List.mem_range.mpr (by omega)
  have bDef : f.left-a=b := by omega
  have verify := List.all_eq_true.mp elected a aOK
  rw [bDef,if_pos ⟨sizes,ordered,small,dense⟩] at verify
  obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp verify
  refine ⟨first,?_⟩
  intro p q pOK qOK pStable qStable debts
  have line := List.all_eq_true.mp rest p (List.mem_range.mpr (by omega))
  have use := List.all_eq_true.mp line q (List.mem_range.mpr (by omega))
  have bounds : 20<a-p+stableNeed f.removed ∨ 20<b-q+stableNeed f.removed ∨
      a*b-f.edges<twoDebts f a b p q ∨ totalCap f a b p q<floorAt n := of_decide_eq_true use
  omega

#print axioms terminal
#print axioms depth

end Erdos556External.C13TerminalCutNumbers
