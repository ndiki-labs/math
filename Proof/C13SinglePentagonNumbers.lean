module
import all C13PentagonTerminalNumbers

/-! Christian Hissibini, private. Numeric cases in the bipartite exterior
of a single pentagon at block orders forty-three through forty-five. -/
namespace Erdos556External.C13SinglePentagonNumbers

open C13TerminalCutNumbers C13PentagonTerminalNumbers
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def frame (n : Nat) : Frame := step ⟨n,floorAt n,[]⟩ 5

abbrev Survives (n a b p q : Nat) : Prop :=
  (17≤a-p ∧ 17≤b-q ∧ p≤3 ∧ q≤3 ∧ totalCap (frame n) a b p q≤floorAt n+19) ∧
  ((totalCap (frame n) a b p q-sideSlack a p<floorAt n ∧
    totalCap (frame n) a b p q-sideSlack b q<floorAt n)
   ∨ (n=45 ∧ a=20 ∧ b=20 ∧ p=2 ∧ q=2))

private def audit (n : Nat) : Bool :=
  let f := frame n
  (List.range 21).all (fun a=>
    let b := f.left-a
    if a+b=f.left ∧ a≤b ∧ b≤20 ∧ f.edges≤a*b then
      sideCheck f a b && (List.range (a+1)).all (fun p=>
        (List.range (b+1)).all (fun q=>
          decide (¬Valid f a b p q ∨ totalCap f a b p q<floorAt n ∨ Survives n a b p q)))
    else true)

private theorem checked43 : audit 43=true := by decide +kernel
private theorem checked44 : audit 44=true := by decide +kernel
private theorem checked45 : audit 45=true := by decide +kernel

theorem classify (n : Nat) (lo : 43≤n) (hi : n≤45)
    (a b : Nat) (sizes : a+b=n-5) (ordered : a≤b) (small : b≤20)
    (dense : (frame n).edges≤a*b) :
    sideCheck (frame n) a b=true ∧
      ∀ p q,p≤a → q≤b → Valid (frame n) a b p q →
        totalCap (frame n) a b p q<floorAt n ∨ Survives n a b p q := by
  have cases : n=43 ∨ n=44 ∨ n=45 := by omega
  have verified : audit n=true := by rcases cases with rfl|rfl|rfl
                                     exact checked43
                                     exact checked44
                                     exact checked45
  let f := frame n
  change a+b=f.left at sizes
  have aOK : a∈List.range 21 := List.mem_range.mpr (by omega)
  have bDef : f.left-a=b := by omega
  have each := List.all_eq_true.mp verified a aOK
  change (if a+(f.left-a)=f.left ∧ a≤f.left-a ∧ f.left-a≤20 ∧ f.edges≤a*(f.left-a)
    then sideCheck f a (f.left-a) && (List.range (a+1)).all (fun p=>
        (List.range (f.left-a+1)).all (fun q=>decide (¬Valid f a (f.left-a) p q ∨
          totalCap f a (f.left-a) p q<floorAt n ∨ Survives n a (f.left-a) p q))) else true)=true at each
  rw [bDef,ite_eq_left ⟨sizes,ordered,small,dense⟩] at each
  obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp each
  refine ⟨first,?_⟩
  intro p q pOK qOK valid
  have line := List.all_eq_true.mp rest p (List.mem_range.mpr (by omega))
  have test := List.all_eq_true.mp line q (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true test : ¬Valid f a b p q ∨ _).resolve_left (fun invalid=>invalid valid)

set_option pp.fullNames true in
#check @classify
#print axioms classify

end Erdos556External.C13SinglePentagonNumbers
